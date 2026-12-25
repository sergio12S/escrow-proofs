import EscrowProofs.Model

namespace Escrow.NeverStuck
open Escrow

set_option maxHeartbeats 800000


def Good (Buyer Arb Amt : Nat) (j : Job) : Prop :=
  j.buyer = Buyer ∧ j.arbiter = Arb ∧ j.amount = Amt ∧
  match j.status with
  | .opened =>
      j.worker = 0 ∧ j.result = 0 ∧ j.vault = Amt + j.gifts ∧ ∀ p, j.got p = 0
  | .assigned =>
      j.worker ≠ 0 ∧ j.worker ≠ Buyer ∧ j.worker ≠ Arb ∧ j.worker ≠ 1 ∧
      j.vault = Amt + j.gifts ∧ ∀ p, j.got p = 0
  | .submitted =>
      j.worker ≠ 0 ∧ j.worker ≠ Buyer ∧ j.worker ≠ Arb ∧ j.worker ≠ 1 ∧
      j.vault = Amt + j.gifts ∧ ∀ p, j.got p = 0
  | .disputed =>
      j.worker ≠ 0 ∧ j.worker ≠ Buyer ∧ j.worker ≠ Arb ∧ j.worker ≠ 1 ∧
      j.vault = Amt + j.gifts ∧ ∀ p, j.got p = 0
  | .paid =>
      j.worker ≠ 0 ∧ j.vault = 0 ∧
      j.got j.worker = Amt - Amt / 50 ∧ j.got 1 = Amt / 50 ∧
      j.got Buyer = j.gifts ∧
      (∀ p, p ≠ j.worker → p ≠ 1 → p ≠ Buyer → j.got p = 0)
  | .refunded =>
      j.vault = 0 ∧ j.got Buyer = Amt + j.gifts ∧ ∀ p, p ≠ Buyer → j.got p = 0

theorem good_start (Buyer Arb Amt d : Nat) :
    Good Buyer Arb Amt (start Buyer Arb Amt d) := by
  refine ⟨rfl, rfl, rfl, ?_⟩; simp [start]

theorem got_after_worker_treasury_buyer (j : Job) (rest fee gifts Buyer : Nat)
    (hg : ∀ q, j.got q = 0)
    (hw1 : j.worker ≠ 1) (hwB : j.worker ≠ Buyer) (h1B : (1 : Nat) ≠ Buyer)
    (hv2 : (send (send j j.worker rest) 1 fee).vault = gifts)
    (p : Nat) :
    (send (send (send j j.worker rest) 1 fee) Buyer
      (send (send j j.worker rest) 1 fee).vault).got p =
      if p = j.worker then rest else if p = 1 then fee else if p = Buyer then gifts else 0 := by
  change (if p = Buyer then
      (send (send j j.worker rest) 1 fee).got p +
        (send (send j j.worker rest) 1 fee).vault
    else (send (send j j.worker rest) 1 fee).got p) = _
  rw [hv2]
  change (if p = Buyer then
      (if p = 1 then (send j j.worker rest).got p + fee
        else (send j j.worker rest).got p) + gifts
    else (if p = 1 then (send j j.worker rest).got p + fee
      else (send j j.worker rest).got p)) = _
  have h1s : (send j j.worker rest).got p =
      (if p = j.worker then rest else 0) := by
    simp [send, hg]
  rw [h1s]
  by_cases hw : p = j.worker
  · subst hw; simp [hw1, hwB]
  · by_cases h1 : p = 1
    · subst h1; simp [hw, h1B]
    · by_cases hB : p = Buyer
      · subst hB; simp [hw, h1]
      · simp [hw, h1, hB]

theorem good_payOut (Buyer Arb Amt : Nat) (j : Job)
    (hB : j.buyer = Buyer) (hA : j.arbiter = Arb) (hAmt : j.amount = Amt)
    (hw0 : j.worker ≠ 0) (hwB : j.worker ≠ Buyer) (hw1 : j.worker ≠ 1)
    (h1B : (1 : Nat) ≠ Buyer)
    (hv : j.vault = Amt + j.gifts) (hg : ∀ p, j.got p = 0) :
    Good Buyer Arb Amt (payOut j) := by
  -- Use Amt in the intermediate jobs; relate via hAmt later when reading payOut fields.
  have v1 :
      (send j j.worker (Amt - Amt / 50)).vault = j.gifts + Amt / 50 := by
    simp [send, hv]; omega
  have v2 :
      (send (send j j.worker (Amt - Amt / 50)) 1 (Amt / 50)).vault = j.gifts := by
    simp [send, v1]; omega
  have g3 := got_after_worker_treasury_buyer j (Amt - Amt / 50) (Amt / 50) j.gifts Buyer
    hg hw1 hwB h1B v2
  -- Relate payOut to the Amt-form via rewriting amount
  have pay_buyer : (payOut j).buyer = Buyer := by simp [payOut, send, hB]
  have pay_arb : (payOut j).arbiter = Arb := by simp [payOut, send, hA]
  have pay_amt : (payOut j).amount = Amt := by simp [payOut, send, hAmt]
  have pay_worker : (payOut j).worker = j.worker := by simp [payOut, send]
  have pay_gifts : (payOut j).gifts = j.gifts := by simp [payOut, send]
  have pay_status : (payOut j).status = .paid := by simp [payOut, send]
  -- vault of payOut
  have pay_vault : (payOut j).vault = 0 := by
    simp only [payOut, hAmt, hB]
    simpa [send, v2] using (by
      show (send (send (send j j.worker (Amt - Amt / 50)) 1 (Amt / 50)) Buyer
          (send (send j j.worker (Amt - Amt / 50)) 1 (Amt / 50)).vault).vault = 0
      simp [send, v2])
  -- got of payOut equals g3
  have pay_got (p : Nat) : (payOut j).got p =
      if p = j.worker then Amt - Amt / 50 else if p = 1 then Amt / 50 else
        if p = Buyer then j.gifts else 0 := by
    simp only [payOut, hAmt, hB]
    exact g3 p
  refine ⟨pay_buyer, pay_arb, pay_amt, ?_⟩
  -- paid branch of match
  refine And.intro (by simpa [pay_worker] using hw0) ?_
  refine And.intro pay_vault ?_
  refine And.intro ?_ ?_
  · rw [pay_worker, pay_got]
    simp [hw1, hwB]
  refine And.intro ?_ ?_
  · rw [pay_got]
    simp [Ne.symm hw1, h1B]
  refine And.intro ?_ ?_
  · rw [pay_got, pay_gifts]
    simp [Ne.symm hwB, Ne.symm h1B]
  · intro p hp h1 hBb
    have hpW : p ≠ j.worker := by simpa [pay_worker] using hp
    rw [pay_got]
    simp [hpW, h1, hBb]

theorem good_refund (Buyer Arb Amt : Nat) (j : Job)
    (hB : j.buyer = Buyer) (hA : j.arbiter = Arb) (hAmt : j.amount = Amt)
    (hv : j.vault = Amt + j.gifts) (hg : ∀ p, j.got p = 0) :
    Good Buyer Arb Amt (refund j) := by
  have rb : (refund j).buyer = Buyer := by simp [refund, send, hB]
  have ra : (refund j).arbiter = Arb := by simp [refund, send, hA]
  have ram : (refund j).amount = Amt := by simp [refund, send, hAmt]
  have rs : (refund j).status = .refunded := by simp [refund, send]
  have rv : (refund j).vault = 0 := by simp [refund, send, hv]
  have rg : (refund j).gifts = j.gifts := by simp [refund, send]
  refine ⟨rb, ra, ram, ?_⟩
  refine And.intro rv ?_
  refine And.intro ?_ ?_
  · simp [refund, send, hB, hv, hg]
  · intro p hp; simp [refund, send, hB, hg, hp]


theorem step_over (j : Job) (s : Step) (h : isOver j) : step j s = j := by
  cases h with
  | inl hp =>
      match hs : s.act with
      | .gift a => simp [step, hs, isOver, hp]
      | .assign w => simp [step, hs, hp]
      | .submit r => simp [step, hs, hp]
      | .dispute r => simp [step, hs, hp]
      | .approve r => simp [step, hs, hp]
      | .cancel r => simp [step, hs, hp]
      | .decidePay r => simp [step, hs, hp]
      | .decideRefund r => simp [step, hs, hp]
      | .timeout r => simp [step, hs, hp]
  | inr hr =>
      match hs : s.act with
      | .gift a => simp [step, hs, isOver, hr]
      | .assign w => simp [step, hs, hr]
      | .submit r => simp [step, hs, hr]
      | .dispute r => simp [step, hs, hr]
      | .approve r => simp [step, hs, hr]
      | .cancel r => simp [step, hs, hr]
      | .decidePay r => simp [step, hs, hr]
      | .decideRefund r => simp [step, hs, hr]
      | .timeout r => simp [step, hs, hr]


/-- Gift on a non-terminal job preserves Good. -/
theorem good_gift_opened (Buyer Arb Amt : Nat) (j : Job) (a : Nat)
    (hB : j.buyer = Buyer) (hA : j.arbiter = Arb) (hAmt : j.amount = Amt)
    (hs : j.status = .opened)
    (hw : j.worker = 0) (hr : j.result = 0)
    (hv : j.vault = Amt + j.gifts) (hg : ∀ p, j.got p = 0) :
    Good Buyer Arb Amt { j with vault := j.vault + a, gifts := j.gifts + a } := by
  refine ⟨hB, hA, hAmt, ?_⟩
  simp [hs, hw, hr, hg]
  omega

theorem good_gift_assigned (Buyer Arb Amt : Nat) (j : Job) (a : Nat)
    (hB : j.buyer = Buyer) (hA : j.arbiter = Arb) (hAmt : j.amount = Amt)
    (hs : j.status = .assigned)
    (hw0 : j.worker ≠ 0) (hwB : j.worker ≠ Buyer) (hwA : j.worker ≠ Arb)
    (hw1 : j.worker ≠ 1)
    (hv : j.vault = Amt + j.gifts) (hg : ∀ p, j.got p = 0) :
    Good Buyer Arb Amt { j with vault := j.vault + a, gifts := j.gifts + a } := by
  refine ⟨hB, hA, hAmt, ?_⟩
  simp [hs, hw0, hwB, hwA, hw1, hg]; omega

theorem good_gift_submitted (Buyer Arb Amt : Nat) (j : Job) (a : Nat)
    (hB : j.buyer = Buyer) (hA : j.arbiter = Arb) (hAmt : j.amount = Amt)
    (hs : j.status = .submitted)
    (hw0 : j.worker ≠ 0) (hwB : j.worker ≠ Buyer) (hwA : j.worker ≠ Arb)
    (hw1 : j.worker ≠ 1)
    (hv : j.vault = Amt + j.gifts) (hg : ∀ p, j.got p = 0) :
    Good Buyer Arb Amt { j with vault := j.vault + a, gifts := j.gifts + a } := by
  refine ⟨hB, hA, hAmt, ?_⟩
  simp [hs, hw0, hwB, hwA, hw1, hg]; omega

theorem good_gift_disputed (Buyer Arb Amt : Nat) (j : Job) (a : Nat)
    (hB : j.buyer = Buyer) (hA : j.arbiter = Arb) (hAmt : j.amount = Amt)
    (hs : j.status = .disputed)
    (hw0 : j.worker ≠ 0) (hwB : j.worker ≠ Buyer) (hwA : j.worker ≠ Arb)
    (hw1 : j.worker ≠ 1)
    (hv : j.vault = Amt + j.gifts) (hg : ∀ p, j.got p = 0) :
    Good Buyer Arb Amt { j with vault := j.vault + a, gifts := j.gifts + a } := by
  refine ⟨hB, hA, hAmt, ?_⟩
  simp [hs, hw0, hwB, hwA, hw1, hg]; omega

theorem good_step (Buyer Arb Amt : Nat) (h1B : (1 : Nat) ≠ Buyer)
    (j : Job) (s : Step) (h : Good Buyer Arb Amt j) :
    Good Buyer Arb Amt (step j s) := by
  obtain ⟨hB, hA, hAmt, hrest⟩ := h
  by_cases hover : isOver j
  · simpa [step_over j s hover] using ⟨hB, hA, hAmt, hrest⟩
  match hs : j.status with
  | .paid | .refunded => exact False.elim (hover (by simp [isOver, hs]))
  | .opened =>
      have hrest' : j.worker = 0 ∧ j.result = 0 ∧ j.vault = Amt + j.gifts ∧ ∀ p, j.got p = 0 := by simpa [hs] using hrest
      obtain ⟨hw0, hr0, hv, hg⟩ := hrest'
      match ha : s.act with
      | .assign w =>
          by_cases hc : j.status = .opened ∧ s.who = j.buyer ∧ s.now < j.deadline ∧
              w ≠ j.buyer ∧ w ≠ 0 ∧ w ≠ j.arbiter ∧ w ≠ 1
          · simp [step, ha, hc]
            refine ⟨hB, hA, hAmt, ?_⟩
            have ⟨_, _, _, hwB, hw0', hwA, hw1⟩ := hc
            exact ⟨hw0', by simpa [hB] using hwB, by simpa [hA] using hwA, hw1, hv, hg⟩
          · simpa [step, ha, hc] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
      | .cancel r =>
          by_cases hc :
            ((s.who = j.buyer ∧ (j.status = .opened ∨
                (j.status = .assigned ∧ j.deadline < s.now))) ∨
              (s.who = j.worker ∧
                (j.status = .assigned ∨ j.status = .submitted ∨ j.status = .disputed))) ∧
              r = j.result
          · simpa [step, ha, hc] using good_refund Buyer Arb Amt j hB hA hAmt hv hg
          · simpa [step, ha, hc] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
      | .gift a =>
          have : ¬ isOver j := hover
          simpa [step, ha, this] using
            good_gift_opened Buyer Arb Amt j a hB hA hAmt hs hw0 hr0 hv hg
      | .submit r | .dispute r | .approve r | .decidePay r | .decideRefund r | .timeout r =>
          simpa [step, ha, hs] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
  | .assigned =>
      have hrest' : j.worker ≠ 0 ∧ j.worker ≠ Buyer ∧ j.worker ≠ Arb ∧ j.worker ≠ 1 ∧
          j.vault = Amt + j.gifts ∧ ∀ p, j.got p = 0 := by simpa [hs] using hrest
      obtain ⟨hw0, hwB, hwA, hw1, hv, hg⟩ := hrest'
      match ha : s.act with
      | .submit r =>
          by_cases hc : j.status = .assigned ∧ s.who = j.worker ∧ s.now ≤ j.deadline ∧ r ≠ 0
          · simpa [step, ha, hc] using
              ⟨hB, hA, hAmt, hw0, hwB, hwA, hw1, hv, hg⟩
          · simpa [step, ha, hc] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
      | .cancel r =>
          by_cases hc :
            ((s.who = j.buyer ∧ (j.status = .opened ∨
                (j.status = .assigned ∧ j.deadline < s.now))) ∨
              (s.who = j.worker ∧
                (j.status = .assigned ∨ j.status = .submitted ∨ j.status = .disputed))) ∧
              r = j.result
          · simpa [step, ha, hc] using good_refund Buyer Arb Amt j hB hA hAmt hv hg
          · simpa [step, ha, hc] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
      | .gift a =>
          have : ¬ isOver j := hover
          simpa [step, ha, this] using
            good_gift_assigned Buyer Arb Amt j a hB hA hAmt hs hw0 hwB hwA hw1 hv hg
      | .assign w | .dispute r | .approve r | .decidePay r | .decideRefund r | .timeout r =>
          simpa [step, ha, hs] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
  | .submitted =>
      have hrest' : j.worker ≠ 0 ∧ j.worker ≠ Buyer ∧ j.worker ≠ Arb ∧ j.worker ≠ 1 ∧
          j.vault = Amt + j.gifts ∧ ∀ p, j.got p = 0 := by simpa [hs] using hrest
      obtain ⟨hw0, hwB, hwA, hw1, hv, hg⟩ := hrest'
      match ha : s.act with
      | .dispute r =>
          by_cases hc : j.status = .submitted ∧ (s.who = j.buyer ∨ s.who = j.worker) ∧
              r = j.result
          · simpa [step, ha, hc] using
              ⟨hB, hA, hAmt, hw0, hwB, hwA, hw1, hv, hg⟩
          · simpa [step, ha, hc] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
      | .approve r =>
          by_cases hc : s.who = j.buyer ∧ (j.status = .submitted ∨ j.status = .disputed) ∧
              r = j.result
          · simpa [step, ha, hc] using
              good_payOut Buyer Arb Amt j hB hA hAmt hw0 hwB hw1 h1B hv hg
          · simpa [step, ha, hc] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
      | .cancel r =>
          by_cases hc :
            ((s.who = j.buyer ∧ (j.status = .opened ∨
                (j.status = .assigned ∧ j.deadline < s.now))) ∨
              (s.who = j.worker ∧
                (j.status = .assigned ∨ j.status = .submitted ∨ j.status = .disputed))) ∧
              r = j.result
          · simpa [step, ha, hc] using good_refund Buyer Arb Amt j hB hA hAmt hv hg
          · simpa [step, ha, hc] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
      | .timeout r =>
          by_cases hc : (j.status = .submitted ∨ j.status = .disputed) ∧
              j.deadline < s.now ∧ r = j.result
          · simpa [step, ha, hc] using
              good_payOut Buyer Arb Amt j hB hA hAmt hw0 hwB hw1 h1B hv hg
          · simpa [step, ha, hc] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
      | .gift a =>
          have : ¬ isOver j := hover
          simpa [step, ha, this] using
            good_gift_submitted Buyer Arb Amt j a hB hA hAmt hs hw0 hwB hwA hw1 hv hg
      | .assign w | .submit r | .decidePay r | .decideRefund r =>
          simpa [step, ha, hs] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
  | .disputed =>
      have hrest' : j.worker ≠ 0 ∧ j.worker ≠ Buyer ∧ j.worker ≠ Arb ∧ j.worker ≠ 1 ∧
          j.vault = Amt + j.gifts ∧ ∀ p, j.got p = 0 := by simpa [hs] using hrest
      obtain ⟨hw0, hwB, hwA, hw1, hv, hg⟩ := hrest'
      match ha : s.act with
      | .approve r =>
          by_cases hc : s.who = j.buyer ∧ (j.status = .submitted ∨ j.status = .disputed) ∧
              r = j.result
          · simpa [step, ha, hc] using
              good_payOut Buyer Arb Amt j hB hA hAmt hw0 hwB hw1 h1B hv hg
          · simpa [step, ha, hc] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
      | .cancel r =>
          by_cases hc :
            ((s.who = j.buyer ∧ (j.status = .opened ∨
                (j.status = .assigned ∧ j.deadline < s.now))) ∨
              (s.who = j.worker ∧
                (j.status = .assigned ∨ j.status = .submitted ∨ j.status = .disputed))) ∧
              r = j.result
          · simpa [step, ha, hc] using good_refund Buyer Arb Amt j hB hA hAmt hv hg
          · simpa [step, ha, hc] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
      | .decidePay r =>
          by_cases hc : s.who = j.arbiter ∧ j.status = .disputed ∧ r = j.result
          · simpa [step, ha, hc] using
              good_payOut Buyer Arb Amt j hB hA hAmt hw0 hwB hw1 h1B hv hg
          · simpa [step, ha, hc] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
      | .decideRefund r =>
          by_cases hc : s.who = j.arbiter ∧ j.status = .disputed ∧ r = j.result
          · simpa [step, ha, hc] using good_refund Buyer Arb Amt j hB hA hAmt hv hg
          · simpa [step, ha, hc] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
      | .timeout r =>
          by_cases hc : (j.status = .submitted ∨ j.status = .disputed) ∧
              j.deadline < s.now ∧ r = j.result
          · simpa [step, ha, hc] using
              good_payOut Buyer Arb Amt j hB hA hAmt hw0 hwB hw1 h1B hv hg
          · simpa [step, ha, hc] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩
      | .gift a =>
          have : ¬ isOver j := hover
          simpa [step, ha, this] using
            good_gift_disputed Buyer Arb Amt j a hB hA hAmt hs hw0 hwB hwA hw1 hv hg
      | .assign w | .submit r | .dispute r =>
          simpa [step, ha, hs] using ⟨hB, hA, hAmt, by simpa [hs] using hrest⟩

theorem good_run (Buyer Arb Amt : Nat) (h1B : (1 : Nat) ≠ Buyer)
    (j : Job) (steps : List Step) (h : Good Buyer Arb Amt j) :
    Good Buyer Arb Amt (run j steps) := by
  induction steps generalizing j with
  | nil => simpa [run] using h
  | cons s rest ih =>
      change Good Buyer Arb Amt (run (step j s) rest)
      exact ih _ (good_step Buyer Arb Amt h1B j s h)

theorem good_implies_no_loss (Buyer Arb Amt : Nat) (j : Job)
    (h : Good Buyer Arb Amt j) :
    (¬ isOver j → j.vault = Amt + j.gifts ∧ ∀ p, j.got p = 0) ∧
    (j.status = .paid → j.vault = 0 ∧ j.got j.worker = Amt - Amt / 50 ∧
      j.got 1 = Amt / 50 ∧ j.got Buyer = j.gifts ∧
      ∀ p, p ≠ j.worker → p ≠ 1 → p ≠ Buyer → j.got p = 0) ∧
    (j.status = .refunded → j.vault = 0 ∧ j.got Buyer = Amt + j.gifts ∧
      ∀ p, p ≠ Buyer → j.got p = 0) := by
  obtain ⟨_, _, _, hrest⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hnot
    match hs : j.status with
    | .paid | .refunded => exact False.elim (hnot (by simp [isOver, hs]))
    | .opened =>
        have hrest' : j.worker = 0 ∧ j.result = 0 ∧
            j.vault = Amt + j.gifts ∧ ∀ p, j.got p = 0 := by simpa [hs] using hrest
        exact ⟨hrest'.2.2.1, hrest'.2.2.2⟩
    | .assigned =>
        have hrest' : j.worker ≠ 0 ∧ j.worker ≠ Buyer ∧ j.worker ≠ Arb ∧ j.worker ≠ 1 ∧
            j.vault = Amt + j.gifts ∧ ∀ p, j.got p = 0 := by simpa [hs] using hrest
        exact ⟨hrest'.2.2.2.2.1, hrest'.2.2.2.2.2⟩
    | .submitted =>
        have hrest' : j.worker ≠ 0 ∧ j.worker ≠ Buyer ∧ j.worker ≠ Arb ∧ j.worker ≠ 1 ∧
            j.vault = Amt + j.gifts ∧ ∀ p, j.got p = 0 := by simpa [hs] using hrest
        exact ⟨hrest'.2.2.2.2.1, hrest'.2.2.2.2.2⟩
    | .disputed =>
        have hrest' : j.worker ≠ 0 ∧ j.worker ≠ Buyer ∧ j.worker ≠ Arb ∧ j.worker ≠ 1 ∧
            j.vault = Amt + j.gifts ∧ ∀ p, j.got p = 0 := by simpa [hs] using hrest
        exact ⟨hrest'.2.2.2.2.1, hrest'.2.2.2.2.2⟩
  · intro hp
    have hrest' :
        j.worker ≠ 0 ∧ j.vault = 0 ∧
        j.got j.worker = Amt - Amt / 50 ∧ j.got 1 = Amt / 50 ∧
        j.got Buyer = j.gifts ∧
        ∀ p, p ≠ j.worker → p ≠ 1 → p ≠ Buyer → j.got p = 0 := by simpa [hp] using hrest
    exact hrest'.2
  · intro hr; simpa [hr] using hrest


theorem open_deadline_bound (buyer arbiter amount deadline now last : Nat)
    (h : canOpen buyer arbiter amount deadline now) (hnow : now ≤ last) :
    deadline ≤ last + 30 * day := by
  have : now < deadline := h.2.2.2.2.2.2.2.1
  have : deadline - now ≤ 30 * day := h.2.2.2.2.2.2.2.2
  omega

def SameDeadline (deadline : Nat) (j : Job) : Prop :=
  (j.status = .opened ∨ j.status = .assigned) → j.deadline = deadline

theorem sameDeadline_start (b a amt d : Nat) : SameDeadline d (start b a amt d) := by
  intro _; rfl

private theorem not_open_assigned {s : Status}
    (h : s = .submitted ∨ s = .disputed ∨ s = .paid ∨ s = .refunded) :
    s ≠ .opened ∧ s ≠ .assigned := by
  cases h with
  | inl h => simp [h]
  | inr h => cases h with | inl h => simp [h] | inr h => cases h <;> simp_all

theorem sameDeadline_step (deadline : Nat) (j : Job) (s : Step)
    (h : SameDeadline deadline j) : SameDeadline deadline (step j s) := by
  intro hs'
  match hs : j.status with
  | .opened =>
      have hdl : j.deadline = deadline := h (Or.inl hs)
      match ha : s.act with
      | .assign w =>
          by_cases hc : j.status = .opened ∧ s.who = j.buyer ∧ s.now < j.deadline ∧
              w ≠ j.buyer ∧ w ≠ 0 ∧ w ≠ j.arbiter ∧ w ≠ 1
          · simpa [step, ha, hc] using hdl
          · simpa [step, ha, hc] using hdl
      | .cancel r =>
          by_cases hc :
            ((s.who = j.buyer ∧ (j.status = .opened ∨
                (j.status = .assigned ∧ j.deadline < s.now))) ∨
              (s.who = j.worker ∧
                (j.status = .assigned ∨ j.status = .submitted ∨ j.status = .disputed))) ∧
              r = j.result
          · have hrf : step j s = refund j := by simp [step, ha, hc]
            have : (step j s).status = .refunded := by simp [hrf, refund, send]
            simp [this] at hs'
          · simpa [step, ha, hc] using hdl
      | .gift a =>
          have : ¬ isOver j := by simp [isOver, hs]
          simpa [step, ha, this] using hdl
      | .submit r | .dispute r | .approve r | .decidePay r | .decideRefund r | .timeout r =>
          simpa [step, ha, hs] using hdl
  | .assigned =>
      have hdl : j.deadline = deadline := h (Or.inr hs)
      match ha : s.act with
      | .submit r =>
          by_cases hc : j.status = .assigned ∧ s.who = j.worker ∧ s.now ≤ j.deadline ∧ r ≠ 0
          · have : (step j s).status = .submitted := by simp [step, ha, hc]
            simp [this] at hs'
          · simpa [step, ha, hc] using hdl
      | .cancel r =>
          by_cases hc :
            ((s.who = j.buyer ∧ (j.status = .opened ∨
                (j.status = .assigned ∧ j.deadline < s.now))) ∨
              (s.who = j.worker ∧
                (j.status = .assigned ∨ j.status = .submitted ∨ j.status = .disputed))) ∧
              r = j.result
          · have hrf : step j s = refund j := by simp [step, ha, hc]
            have : (step j s).status = .refunded := by simp [hrf, refund, send]
            simp [this] at hs'
          · simpa [step, ha, hc] using hdl
      | .gift a =>
          have : ¬ isOver j := by simp [isOver, hs]
          simpa [step, ha, this] using hdl
      | .assign w | .dispute r | .approve r | .decidePay r | .decideRefund r | .timeout r =>
          simpa [step, ha, hs] using hdl
  | .submitted =>
      have hne := not_open_assigned (Or.inl hs)
      have hne' : (step j s).status ≠ .opened ∧ (step j s).status ≠ .assigned := by
        match ha : s.act with
        | .dispute r =>
            by_cases hc : j.status = .submitted ∧ (s.who = j.buyer ∨ s.who = j.worker) ∧
                r = j.result
            · simp [step, ha, hc]
            · simp [step, ha, hc]; exact hne
        | .approve r =>
            by_cases hc : s.who = j.buyer ∧ (j.status = .submitted ∨ j.status = .disputed) ∧
                r = j.result
            · simp [step, ha, hc, payOut]
            · simp [step, ha, hc]; exact hne
        | .cancel r =>
            by_cases hc :
              ((s.who = j.buyer ∧ (j.status = .opened ∨
                  (j.status = .assigned ∧ j.deadline < s.now))) ∨
                (s.who = j.worker ∧
                  (j.status = .assigned ∨ j.status = .submitted ∨ j.status = .disputed))) ∧
                r = j.result
            · simp [step, ha, hc, refund]
            · simp [step, ha, hc]; exact hne
        | .timeout r =>
            by_cases hc : (j.status = .submitted ∨ j.status = .disputed) ∧
                j.deadline < s.now ∧ r = j.result
            · simp [step, ha, hc, payOut]
            · simp [step, ha, hc]; exact hne
        | .gift a =>
            have : ¬ isOver j := by simp [isOver, hs]
            simp [step, ha, this]; exact hne
        | .assign w | .submit r | .decidePay r | .decideRefund r =>
            simp [step, ha, hs]
      cases hs' with | inl hx => exact absurd hx hne'.1 | inr hx => exact absurd hx hne'.2
  | .disputed =>
      have hne := not_open_assigned (Or.inr (Or.inl hs))
      have hne' : (step j s).status ≠ .opened ∧ (step j s).status ≠ .assigned := by
        match ha : s.act with
        | .approve r =>
            by_cases hc : s.who = j.buyer ∧ (j.status = .submitted ∨ j.status = .disputed) ∧
                r = j.result
            · simp [step, ha, hc, payOut]
            · simp [step, ha, hc]; exact hne
        | .cancel r =>
            by_cases hc :
              ((s.who = j.buyer ∧ (j.status = .opened ∨
                  (j.status = .assigned ∧ j.deadline < s.now))) ∨
                (s.who = j.worker ∧
                  (j.status = .assigned ∨ j.status = .submitted ∨ j.status = .disputed))) ∧
                r = j.result
            · simp [step, ha, hc, refund]
            · simp [step, ha, hc]; exact hne
        | .decidePay r =>
            by_cases hc : s.who = j.arbiter ∧ j.status = .disputed ∧ r = j.result
            · simp [step, ha, hc, payOut]
            · simp [step, ha, hc]; exact hne
        | .decideRefund r =>
            by_cases hc : s.who = j.arbiter ∧ j.status = .disputed ∧ r = j.result
            · simp [step, ha, hc, refund]
            · simp [step, ha, hc]; exact hne
        | .timeout r =>
            by_cases hc : (j.status = .submitted ∨ j.status = .disputed) ∧
                j.deadline < s.now ∧ r = j.result
            · simp [step, ha, hc, payOut]
            · simp [step, ha, hc]; exact hne
        | .gift a =>
            have : ¬ isOver j := by simp [isOver, hs]
            simp [step, ha, this]; exact hne
        | .assign w | .submit r | .dispute r =>
            simp [step, ha, hs]
      cases hs' with | inl hx => exact absurd hx hne'.1 | inr hx => exact absurd hx hne'.2
  | .paid =>
      have : step j s = j := step_over j s (Or.inl hs)
      have hne := not_open_assigned (Or.inr (Or.inr (Or.inl hs)))
      simp [this] at hs'
      cases hs' with | inl hx => exact absurd hx hne.1 | inr hx => exact absurd hx hne.2
  | .refunded =>
      have : step j s = j := step_over j s (Or.inr hs)
      have hne := not_open_assigned (Or.inr (Or.inr (Or.inr hs)))
      simp [this] at hs'
      cases hs' with | inl hx => exact absurd hx hne.1 | inr hx => exact absurd hx hne.2

theorem sameDeadline_run (deadline : Nat) (j : Job) (steps : List Step)
    (h : SameDeadline deadline j) : SameDeadline deadline (run j steps) := by
  induction steps generalizing j with
  | nil => simpa [run] using h
  | cons s rest ih => exact ih _ (sameDeadline_step deadline j s h)

theorem buyer_can_finish (Buyer Arb Amt : Nat) (j : Job) (later : Nat)
    (hB : j.buyer = Buyer)
    (hg : Good Buyer Arb Amt j) (hnot : ¬ isOver j)
    (hdl : (j.status = .opened ∨ j.status = .assigned) → j.deadline < later) :
    ∃ act, isOver (step j { who := Buyer, now := later, act := act }) := by
  match hs : j.status with
  | .paid | .refunded => exact False.elim (hnot (by simp [isOver, hs]))
  | .opened =>
      refine ⟨.cancel j.result, ?_⟩
      have hcond :
          ((Buyer = j.buyer ∧ (j.status = .opened ∨
              (j.status = .assigned ∧ j.deadline < later))) ∨
            (Buyer = j.worker ∧
              (j.status = .assigned ∨ j.status = .submitted ∨ j.status = .disputed))) ∧
            j.result = j.result :=
        ⟨Or.inl ⟨by rw [hB], Or.inl hs⟩, rfl⟩
      have : step j { who := Buyer, now := later, act := .cancel j.result } = refund j := by
        simp [step, hcond]
      simpa [this, isOver, refund] using Or.inr rfl
  | .assigned =>
      have hdl' : j.deadline < later := hdl (Or.inr hs)
      refine ⟨.cancel j.result, ?_⟩
      have hcond :
          ((Buyer = j.buyer ∧ (j.status = .opened ∨
              (j.status = .assigned ∧ j.deadline < later))) ∨
            (Buyer = j.worker ∧
              (j.status = .assigned ∨ j.status = .submitted ∨ j.status = .disputed))) ∧
            j.result = j.result :=
        ⟨Or.inl ⟨by rw [hB], Or.inr ⟨hs, hdl'⟩⟩, rfl⟩
      have : step j { who := Buyer, now := later, act := .cancel j.result } = refund j := by
        simp [step, hcond]
      simpa [this, isOver, refund] using Or.inr rfl
  | .submitted =>
      refine ⟨.approve j.result, ?_⟩
      have hcond : Buyer = j.buyer ∧ (j.status = .submitted ∨ j.status = .disputed) ∧
          j.result = j.result := ⟨by rw [hB], Or.inl hs, rfl⟩
      have : step j { who := Buyer, now := later, act := .approve j.result } = payOut j := by
        simp [step, hcond]
      simpa [this, isOver, payOut] using Or.inl rfl
  | .disputed =>
      refine ⟨.approve j.result, ?_⟩
      have hcond : Buyer = j.buyer ∧ (j.status = .submitted ∨ j.status = .disputed) ∧
          j.result = j.result := ⟨by rw [hB], Or.inr hs, rfl⟩
      have : step j { who := Buyer, now := later, act := .approve j.result } = payOut j := by
        simp [step, hcond]
      simpa [this, isOver, payOut] using Or.inl rfl

/-- The money never gets stuck. If the last call was at time `last` or before, then from
30 days later on the buyer alone can end the job with a single call, whatever happened before.
No worker, no arbiter and nobody at Manus Pay is needed for that. -/
theorem never_stuck (buyer arbiter amount deadline now last : Nat)
    (h : canOpen buyer arbiter amount deadline now) (hnow : now ≤ last)
    (steps : List Step) (ht : ∀ s ∈ steps, s.now ≤ last) :
    let j := run (start buyer arbiter amount deadline) steps
    isOver j ∨ ∀ later, last + 30 * day < later →
      ∃ act, isOver (step j { who := buyer, now := later, act := act }) := by
  have h1B : (1 : Nat) ≠ buyer := by have := h.2.1; exact Ne.symm this
  have g0 := good_start buyer arbiter amount deadline
  have g := good_run buyer arbiter amount h1B (start buyer arbiter amount deadline) steps g0
  have sd := sameDeadline_run deadline (start buyer arbiter amount deadline) steps
    (sameDeadline_start buyer arbiter amount deadline)
  have hdead := open_deadline_bound buyer arbiter amount deadline now last h hnow
  change isOver (run (start buyer arbiter amount deadline) steps) ∨ _
  by_cases hover : isOver (run (start buyer arbiter amount deadline) steps)
  · exact Or.inl hover
  · refine Or.inr ?_
    intro later hlater
    let j := run (start buyer arbiter amount deadline) steps
    have hB : j.buyer = buyer := g.1
    refine buyer_can_finish buyer arbiter amount j later hB g hover ?_
    intro hs
    have : j.deadline = deadline := sd hs
    exact this ▸ Nat.lt_of_le_of_lt hdead hlater

end Escrow.NeverStuck
