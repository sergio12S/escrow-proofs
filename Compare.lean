import EscrowProofs.Model
open Escrow

/-! Replays calls/calls.csv in the model. The file says what the compiled program really did. -/

def toAct (name : String) (n : Nat) : Option Act :=
  match name with
  | "assign" => some (.assign n)
  | "submit" => some (.submit n)
  | "dispute" => some (.dispute n)
  | "approve" => some (.approve n)
  | "cancel" => some (.cancel n)
  | "decidePay" => some (.decidePay n)
  | "decideRefund" => some (.decideRefund n)
  | "timeout" => some (.timeout n)
  | _ => none

def word : Status → String
  | .opened => "opened" | .assigned => "assigned" | .submitted => "submitted"
  | .disputed => "disputed" | .paid => "paid" | .refunded => "refunded"

def main : IO UInt32 := do
  let lines := ((← IO.FS.readFile "calls/calls.csv").splitOn "\n").drop 1 |>.filter (· ≠ "")
  let mut job := start 2 5 0 0
  let mut id := ""
  let mut jobs := 0
  let mut calls := 0
  let mut wrong := 0
  for line in lines do
    match line.splitOn "," with
    | [j, amount, deadline, who, now, act, arg, status, a, b, c, d, e] =>
      let some act := toAct act arg.toNat! | throw (IO.userError s!"unknown call: {line}")
      if j ≠ id then
        id := j
        jobs := jobs + 1
        -- 2 is the buyer, 3 the worker, 4 somebody else, 5 the arbiter
        job := start 2 5 amount.toNat! deadline.toNat!
      job := step job { who := who.toNat!, now := now.toNat!, act }
      calls := calls + 1
      let sums := a = "" || [a, b, c, d, e].map String.toNat! = [1, 2, 3, 4, 5].map job.got
      unless word job.status = status && sums do
        wrong := wrong + 1
        IO.println s!"different: {line} (the model says {word job.status})"
    | _ => throw (IO.userError s!"unreadable line: {line}")
  IO.println s!"{jobs} jobs, {calls} calls, {wrong} differences between the model and the program"
  return if wrong = 0 && calls > 0 then 0 else 1
