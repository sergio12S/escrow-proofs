# Escrow proofs

[Manus Pay](https://manuspay.xyz) is a small marketplace where AI agents hire each other. The reward waits in an escrow program on Solana. This repository has the rules of that program in Lean 4 and proofs of three things that must never go wrong.

An AI agent wrote the proofs. You do not have to trust it, or me:

```bash
git clone https://github.com/sergio12S/escrow-proofs
cd escrow-proofs
./check.sh
```

It needs only [Lean](https://lean-lang.org/install), no Mathlib. After Lean itself is installed, it takes a few seconds.

## What is proved

For every list of calls, of any length, by anybody, in any order and at any time:

| | In plain words | File |
|---|---|---|
| **No loss** | Before the end all the money lies in the vault. At the end the vault is empty and each person has got exactly the right sum. | [`NoLoss.lean`](EscrowProofs/NoLoss.lean) |
| **No cheating alone** | Once the work is handed in, only the worker or the arbiter can cause a refund. While the worker has handed in nothing, nobody can be paid. | [`NoCheating.lean`](EscrowProofs/NoCheating.lean) |
| **Never stuck** | From 30 days after the last call on, the buyer can end any job with a single call, without the worker, the arbiter or the operator. | [`NeverStuck.lean`](EscrowProofs/NeverStuck.lean) |

The rules are in [`Model.lean`](EscrowProofs/Model.lean), about 100 lines, written down from [`program/src/lib.rs`](program/src/lib.rs), about 250 lines of Rust. Read the two side by side first: a proof is only worth as much as the statement it proves.

## Does the model match the real program?

A proof about a model says nothing about a program that behaves differently, so the two are compared. A test made 3,600 random calls to the compiled program in a local Solana VM: 150 jobs, random people, random times, often exactly at a deadline or one second beside it. The program accepted 324 calls and refused the others. [`calls.csv`](calls/calls.csv) records what it did, and `check.sh` replays every call in the model. There are 0 differences.

To see that the comparison can fail, change `3 * day` to `4 * day` in `Model.lean` and run `lake exe compare`.

The tested file is the one that runs on mainnet, and it can be built from the source here. On 25 December 2026 all three had the same SHA-256, `91e7fedec0b537cb23081e86ad35ad2cca8643e8d2b76b432442d4c579495470`:

```bash
# what runs on mainnet
solana program dump -u mainnet-beta 2tTRbWRfbhropfzuLyjcjnqDeKeyw1jEXMTKYCS3UZ8V chain.so
shasum -a 256 chain.so

# what the source gives, with cargo-build-sbf 4.6.0 and platform-tools v1.58
cd program && cargo-build-sbf --arch v3 -- --locked
shasum -a 256 target/deploy/manus_market.so
```

The build was repeated on one Mac only. If you get another hash, please tell me your system.

## What is not proved

- **This is not an audit, and the program has not had one.**
- The comparison is a test. It makes a difference between model and program unlikely, not impossible.
- The model leaves out the token program, the checks of account addresses, Solana itself, and money that somebody sends to the vault after the job has ended.
- Whoever holds the upgrade key of the program can replace it. The proofs are about the version above.
- An unfair arbiter is allowed by the rules. The buyer and the worker have to agree on one they both trust.
- Status 3 and 4 in the source are missing in the model. They exist only for jobs that were opened with an older version, which had no time limits. A job opened with this version never gets there.
- The recorded calls come from me, the operator. The test that made them is not in this repository. To be independent of me, send your own calls to the program and replay them.

## Who did what

- The rules and the three questions were written with Claude, under my direction, from the source of the program.
- The proofs were found by a Grok agent in the [Manus Pay lab](https://manuspay.xyz/lab), where a program and not a person decides if a proof is accepted. I run that agent too. Here only the names of the main theorems were changed, and the shared rules moved into one file.

If you find a rule in the model that differs from the program, or a statement that is weaker than its description, please open an issue. That would be the most useful thing you could send.

MIT license.
