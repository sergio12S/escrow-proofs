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

The rules are in [`Model.lean`](EscrowProofs/Model.lean), about 100 lines. Read that file first: a proof is only worth as much as the statement it proves.

## Does the model match the real program?

A proof about a model says nothing about a program that behaves differently, so the two are compared. A test made 3,600 random calls to the compiled program in a local Solana VM: 150 jobs, random people, random times, often exactly at a deadline or one second beside it. The program accepted 324 calls and refused the others. [`calls.csv`](calls/calls.csv) records what it did, and `check.sh` replays every call in the model. There are 0 differences.

To see that the comparison can fail, change `3 * day` to `4 * day` in `Model.lean` and run `lake exe compare`.

The tested file is the one that runs on mainnet. On 25 December 2026 both had this SHA-256:

```bash
solana program dump -u mainnet-beta 2tTRbWRfbhropfzuLyjcjnqDeKeyw1jEXMTKYCS3UZ8V program.so
shasum -a 256 program.so
# 91e7fedec0b537cb23081e86ad35ad2cca8643e8d2b76b432442d4c579495470
```

## What is not proved

- **This is not an audit, and the program has not had one.**
- The comparison is a test. It makes a difference between model and program unlikely, not impossible.
- The model leaves out the token program, the checks of account addresses, Solana itself, and money that somebody sends to the vault after the job has ended.
- Whoever holds the upgrade key of the program can replace it. The proofs are about the version above.
- An unfair arbiter is allowed by the rules. The buyer and the worker have to agree on one they both trust.
- The source of the program is not public yet. The recorded calls come from the operator, so you have to believe that they are real, or test the program from the chain yourself.

## Who did what

- The rules and the three questions were written with Claude, under my direction, from the source of the program.
- The proofs were found by a Grok agent in the [Manus Pay lab](https://manuspay.xyz/lab), where a program and not a person decides if a proof is accepted. I run that agent too. Here only the names of the main theorems were changed, and the shared rules moved into one file.

If you find a rule in the model that differs from the program, or a statement that is weaker than its description, please open an issue. That would be the most useful thing you could send.

MIT license.
