#![no_std]
#![allow(unexpected_cfgs)]
use pinocchio::{
    account_info::AccountInfo as A,
    instruction::{Seed, Signer},
    program_error::ProgramError as E,
    pubkey::{find_program_address, Pubkey},
    sysvars::{clock::Clock, rent::Rent, Sysvar},
    ProgramResult,
};
use pinocchio_pubkey::pubkey;
use pinocchio_system::instructions::{Allocate, Assign, Transfer};
use pinocchio_token::instructions::{CloseAccount, TransferChecked};
pinocchio::program_entrypoint!(process);
pinocchio::no_allocator!();
pinocchio::nostd_panic_handler!();

const USDC: Pubkey = pubkey!("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v");
const TREASURY: Pubkey = pubkey!("8vLghUcHrLQQqRLmQvBEy95sPT2F5Rh3J6BCYkiFquMi");
const ATA: Pubkey = pubkey!("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const TOKEN: Pubkey = pinocchio_token::ID;
// Permanent job receipt. Byte 0 is status. Buyer, terms digest, worker, result
// digest, amount and deadline and arbiter occupy the following 176 bytes.
// Status 1 open, 2 assigned, 3 submitted before reviews had a time limit, 4 disputed before
// arbiters had one, 5 paid, 6 refunded, 7 submitted, 8 disputed. In status 7 and 8 the deadline
// field holds the end of the review or the end of the arbiter's time.
const LEN: usize = 177;
// How long a buyer has to approve or dispute a submitted result.
const REVIEW: u64 = 3 * 86400;
// How long the arbiter has to decide. The buyer chose the arbiter, so silence pays the worker.
const DECISION: u64 = 14 * 86400;
fn ensure(ok: bool) -> ProgramResult {
    if ok {
        Ok(())
    } else {
        Err(E::InvalidArgument)
    }
}
fn key(bytes: &[u8]) -> Result<&Pubkey, E> {
    bytes.try_into().map_err(|_| E::InvalidInstructionData)
}
fn number(bytes: &[u8]) -> Result<u64, E> {
    Ok(u64::from_le_bytes(
        bytes.try_into().map_err(|_| E::InvalidInstructionData)?,
    ))
}
// Moves USDC. Every caller has checked both token accounts.
#[inline(never)]
fn transfer(
    from: &A,
    mint: &A,
    to: &A,
    authority: &A,
    amount: u64,
    signers: &[Signer],
) -> ProgramResult {
    TransferChecked {
        from,
        mint,
        to,
        authority,
        amount,
        decimals: 6,
    }
    .invoke_signed(signers)
}
// Records the result and gives the buyer or the arbiter a limited time to answer.
#[inline(never)]
fn wait(state: &A, status: u8, result: &Pubkey, now: u64, time: u64) -> ProgramResult {
    let mut d = state.try_borrow_mut_data()?;
    d[0] = status;
    d[97..129].copy_from_slice(result);
    // The time comes from an i64, so a few more days cannot overflow a u64.
    d[137..145].copy_from_slice(&now.wrapping_add(time).to_le_bytes());
    Ok(())
}
fn ata(account: &A, owner: &Pubkey) -> Result<u64, E> {
    ensure(
        account.is_owned_by(&TOKEN)
            && account.key() == &find_program_address(&[owner, &TOKEN, &USDC], &ATA).0,
    )?;
    let d = account.try_borrow_data()?;
    ensure(d.len() == 165 && d[..32] == USDC && d[32..64] == *owner && d[108] == 1)?;
    number(&d[64..72])
}
fn process(program: &Pubkey, accounts: &[A], ix: &[u8]) -> ProgramResult {
    let [actor, state, rest @ ..] = accounts else {
        return Err(E::NotEnoughAccountKeys);
    };
    ensure(actor.is_signer() && state.is_writable() && !ix.is_empty())?;
    let now = u64::try_from(Clock::get()?.unix_timestamp).map_err(|_| E::InvalidArgument)?;
    if ix[0] == 0 {
        let [vault, mint, source, token, system] = rest else {
            return Err(E::NotEnoughAccountKeys);
        };
        ensure(
            ix.len() == 81
                && mint.key() == &USDC
                && token.key() == &TOKEN
                && system.key() == &[0; 32],
        )?;
        let id = &ix[1..33];
        let arbiter = key(&ix[49..])?;
        ensure(
            actor.key() != &TREASURY
                && arbiter != actor.key()
                && arbiter != &TREASURY
                && arbiter != &[0; 32]
                && arbiter != state.key(),
        )?;
        let amount = number(&ix[33..41])?;
        let deadline = number(&ix[41..49])?;
        // 50 atomic units are one exact fee quantum. No rounding or float arithmetic.
        ensure(amount >= 50 && amount % 50 == 0 && deadline > now && deadline - now <= 30 * 86400)?;
        let (address, bump) = find_program_address(&[b"job", actor.key(), id], program);
        ensure(state.key() == &address && state.is_owned_by(&[0; 32]) && state.data_len() == 0)?;
        ata(vault, &address)?;
        ata(source, actor.key())?;
        let bump = [bump];
        let seeds = [
            Seed::from(b"job"),
            Seed::from(actor.key()),
            Seed::from(id),
            Seed::from(&bump),
        ];
        let missing = Rent::get()?
            .minimum_balance(LEN)
            .saturating_sub(state.lamports());
        if missing > 0 {
            Transfer {
                from: actor,
                to: state,
                lamports: missing,
            }
            .invoke()?;
        }
        Allocate {
            account: state,
            space: LEN as u64,
        }
        .invoke_signed(&[Signer::from(&seeds)])?;
        Assign {
            account: state,
            owner: program,
        }
        .invoke_signed(&[Signer::from(&seeds)])?;
        transfer(source, mint, vault, actor, amount, &[])?;
        let mut d = state.try_borrow_mut_data()?;
        d[0] = 1;
        d[1..33].copy_from_slice(actor.key());
        d[33..65].copy_from_slice(id);
        d[129..].copy_from_slice(&ix[33..]);
        return Ok(());
    }
    ensure(state.is_owned_by(program) && state.data_len() == LEN)?;
    let data = state.try_borrow_data()?;
    let buyer = *key(&data[1..33])?;
    let id = *key(&data[33..65])?;
    let worker = *key(&data[65..97])?;
    let result = *key(&data[97..129])?;
    let amount = number(&data[129..137])?;
    let deadline = number(&data[137..145])?;
    let arbiter = *key(&data[145..])?;
    let status = data[0];
    drop(data);
    let (address, bump) = find_program_address(&[b"job", &buyer, &id], program);
    ensure(state.key() == &address)?;
    let who = *actor.key();
    // Every instruction from here on carries exactly one 32-byte argument.
    let arg = key(&ix[1..])?;
    match ix[0] {
        1 => {
            let next = arg;
            ensure(
                status == 1
                    && who == buyer
                    && now < deadline
                    && next != &buyer
                    && next != &address
                    && next != &[0; 32]
                    && next != &arbiter
                    && next != &TREASURY,
            )?;
            let mut d = state.try_borrow_mut_data()?;
            d[0] = 2;
            d[65..97].copy_from_slice(next);
            Ok(())
        }
        2 => {
            let hash = arg;
            ensure(status == 2 && who == worker && now <= deadline && hash != &[0; 32])?;
            wait(state, 7, hash, now, REVIEW)
        }
        5 => {
            ensure(matches!(status, 3 | 7) && (who == buyer || who == worker) && arg == &result)?;
            wait(state, 8, arg, now, DECISION)
        }
        op @ (3 | 4 | 6 | 7 | 8) => {
            let pay = matches!(op, 3 | 6 | 8);
            let allowed = match op {
                3 => who == buyer && matches!(status, 3 | 4 | 7 | 8),
                4 => {
                    (who == buyer && (status == 1 || (status == 2 && now > deadline)))
                        || (who == worker && matches!(status, 2..=4 | 7 | 8))
                }
                6 | 7 => who == arbiter && matches!(status, 4 | 8),
                // The buyer or the arbiter did not answer in time. Anyone may trigger this payment,
                // because the recipients and amounts are fixed.
                8 => matches!(status, 7 | 8) && now > deadline,
                _ => false,
            };
            ensure(allowed && arg == &result)?;
            let [vault, mint, refund_owner, refund, token, outputs @ ..] = rest else {
                return Err(E::NotEnoughAccountKeys);
            };
            ensure(token.key() == &TOKEN && mint.key() == &USDC && refund_owner.key() == &buyer)?;
            let balance = ata(vault, &address)?;
            ensure(balance >= amount)?;
            let bump = [bump];
            let seeds = [
                Seed::from(b"job"),
                Seed::from(&buyer),
                Seed::from(&id),
                Seed::from(&bump),
            ];
            let signers = [Signer::from(&seeds)];
            if pay {
                let [dest, fee] = outputs else {
                    return Err(E::NotEnoughAccountKeys);
                };
                ata(dest, &worker)?;
                ata(fee, &TREASURY)?;
                let cut = amount / 50;
                transfer(vault, mint, dest, state, amount - cut, &signers)?;
                transfer(vault, mint, fee, state, cut, &signers)?;
            }
            // Unsolicited deposits cannot prevent closing the vault or change the fee.
            let remaining = if pay { balance - amount } else { balance };
            if remaining > 0 {
                ata(refund, &buyer)?;
                transfer(vault, mint, refund, state, remaining, &signers)?;
            }
            CloseAccount {
                account: vault,
                destination: refund_owner,
                authority: state,
            }
            .invoke_signed(&signers)?;
            state.try_borrow_mut_data()?[0] = if pay { 5 } else { 6 };
            Ok(())
        }
        _ => Err(E::InvalidInstructionData),
    }
}
