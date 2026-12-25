/-!
The rules of the escrow program of Manus Pay for one job, written down from its Rust source.
People are numbers. 0 is nobody, 1 is the treasury that gets the fee of 2 %.
What this leaves out: the token program, account addresses, and money that somebody sends
to the address of the vault after the job has ended and the vault is closed.
-/

namespace Escrow

inductive Status
  | opened | assigned | submitted | disputed | paid | refunded
deriving DecidableEq

structure Job where
  status : Status
  buyer : Nat
  worker : Nat
  arbiter : Nat
  result : Nat
  amount : Nat
  deadline : Nat
  /-- What lies in the vault now. -/
  vault : Nat
  /-- What people have put into the vault on top of the reward. -/
  gifts : Nat
  /-- What each person has got out of the vault. -/
  got : Nat → Nat

inductive Act
  | assign (worker : Nat)
  | submit (result : Nat)
  | dispute (result : Nat)
  | approve (result : Nat)
  | cancel (result : Nat)
  | decidePay (result : Nat)
  | decideRefund (result : Nat)
  | timeout (result : Nat)
  | gift (amount : Nat)

/-- Somebody does something at some time, in seconds. -/
structure Step where
  who : Nat
  now : Nat
  act : Act

def day : Nat := 86400

/-- The conditions under which the program takes the money and opens a job. -/
def canOpen (buyer arbiter amount deadline now : Nat) : Prop :=
  buyer ≠ 0 ∧ buyer ≠ 1 ∧ arbiter ≠ buyer ∧ arbiter ≠ 1 ∧ arbiter ≠ 0 ∧
  50 ≤ amount ∧ amount % 50 = 0 ∧ now < deadline ∧ deadline - now ≤ 30 * day

def start (buyer arbiter amount deadline : Nat) : Job :=
  { status := .opened, buyer, worker := 0, arbiter, result := 0, amount, deadline,
    vault := amount, gifts := 0, got := fun _ => 0 }

/-- Money leaves the vault and goes to one person. -/
def send (j : Job) (to amount : Nat) : Job :=
  { j with vault := j.vault - amount, got := fun p => if p = to then j.got p + amount else j.got p }

/-- The worker gets the reward without the fee, the treasury the fee, the buyer what is left over. -/
def payOut (j : Job) : Job :=
  let fee := j.amount / 50
  let j1 := send (send j j.worker (j.amount - fee)) 1 fee
  { send j1 j.buyer j1.vault with status := .paid }

def refund (j : Job) : Job := { send j j.buyer j.vault with status := .refunded }

def isOver (j : Job) : Prop := j.status = .paid ∨ j.status = .refunded

instance (j : Job) : Decidable (isOver j) := inferInstanceAs (Decidable (_ ∨ _))

/-- One call of the program. If a condition does not hold, the call fails and nothing changes. -/
def step (j : Job) (s : Step) : Job :=
  match s.act with
  | .assign w =>
    if j.status = .opened ∧ s.who = j.buyer ∧ s.now < j.deadline ∧
        w ≠ j.buyer ∧ w ≠ 0 ∧ w ≠ j.arbiter ∧ w ≠ 1 then
      { j with status := .assigned, worker := w }
    else j
  | .submit r =>
    if j.status = .assigned ∧ s.who = j.worker ∧ s.now ≤ j.deadline ∧ r ≠ 0 then
      { j with status := .submitted, result := r, deadline := s.now + 3 * day }
    else j
  | .dispute r =>
    if j.status = .submitted ∧ (s.who = j.buyer ∨ s.who = j.worker) ∧ r = j.result then
      { j with status := .disputed, deadline := s.now + 14 * day }
    else j
  | .approve r =>
    if s.who = j.buyer ∧ (j.status = .submitted ∨ j.status = .disputed) ∧ r = j.result then
      payOut j
    else j
  | .cancel r =>
    if ((s.who = j.buyer ∧ (j.status = .opened ∨ (j.status = .assigned ∧ j.deadline < s.now))) ∨
        (s.who = j.worker ∧
          (j.status = .assigned ∨ j.status = .submitted ∨ j.status = .disputed))) ∧
        r = j.result then
      refund j
    else j
  | .decidePay r =>
    if s.who = j.arbiter ∧ j.status = .disputed ∧ r = j.result then payOut j else j
  | .decideRefund r =>
    if s.who = j.arbiter ∧ j.status = .disputed ∧ r = j.result then refund j else j
  | .timeout r =>
    if (j.status = .submitted ∨ j.status = .disputed) ∧ j.deadline < s.now ∧ r = j.result then
      payOut j
    else j
  | .gift a => if isOver j then j else { j with vault := j.vault + a, gifts := j.gifts + a }

/-- Any number of calls, by anybody, in any order. -/
def run (j : Job) (steps : List Step) : Job := steps.foldl step j

end Escrow
