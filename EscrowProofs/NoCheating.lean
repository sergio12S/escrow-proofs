import EscrowProofs.Model

namespace Escrow.NoCheating
open Escrow

/-! Proof idea: two small invariants.
1. After the work is handed in, a call by somebody who is neither the worker nor the arbiter keeps
   the status in {submitted, disputed, paid}, and keeps the worker and the arbiter.
2. After any list of calls the job is opened, assigned or refunded, or the list contains a
   submit call made by the worker the job has now. -/

theorem step_arbiter (j : Job) (s : Step) : (step j s).arbiter = j.arbiter := by
  unfold step
  split <;> split <;> rfl

theorem run_arbiter (l : List Step) : ∀ j : Job, (run j l).arbiter = j.arbiter := by
  induction l with
  | nil => intro j; rfl
  | cons s l ih => intro j; exact (ih (step j s)).trans (step_arbiter j s)

def Handed (w a : Nat) (j : Job) : Prop :=
  j.worker = w ∧ j.arbiter = a ∧
    (j.status = .submitted ∨ j.status = .disputed ∨ j.status = .paid)

theorem handed_step (w a : Nat) (j : Job) (s : Step) (h : Handed w a j)
    (hw : s.who ≠ w) (ha : s.who ≠ a) : Handed w a (step j s) := by
  obtain ⟨h1, h2, h3⟩ := h
  subst h1; subst h2
  unfold step
  split <;> split <;> rename_i hc <;>
    first
    | exact ⟨rfl, rfl, h3⟩
    | exact ⟨rfl, rfl, Or.inl rfl⟩
    | exact ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩
    | exact ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩
    | (exfalso; rcases h3 with h3 | h3 | h3 <;> simp [h3, hw, ha] at hc)

theorem handed_run (w a : Nat) (l : List Step) : ∀ j : Job, Handed w a j →
    (∀ s ∈ l, s.who ≠ w ∧ s.who ≠ a) → Handed w a (run j l) := by
  induction l with
  | nil => intro j h _; exact h
  | cons s l ih =>
    intro j h hl
    have hs := hl s (by simp)
    exact ih (step j s) (handed_step w a j s h hs.1 hs.2) (fun t ht => hl t (by simp [ht]))

def Fair (P : Nat → Prop) (j : Job) : Prop :=
  j.status = .opened ∨ j.status = .assigned ∨ j.status = .refunded ∨ P j.worker

theorem fair_step (P : Nat → Prop) (j : Job) (s : Step) (h : Fair P j)
    (hP : ∀ r, s.act = .submit r → P s.who) : Fair P (step j s) := by
  unfold step
  split <;> split <;> rename_i hc <;>
    first
    | exact h
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | (refine Or.inr (Or.inr (Or.inr ?_)); show P j.worker
       rename_i r hr; rw [← hc.2.1]; exact hP _ hr)
    | (refine Or.inr (Or.inr (Or.inr ?_)); show P j.worker
       rcases h with h | h | h | h
       · simp [h] at hc
       · simp [h] at hc
       · simp [h] at hc
       · exact h)

theorem fair_run (P : Nat → Prop) (l : List Step) : ∀ j : Job, Fair P j →
    (∀ s ∈ l, ∀ r, s.act = .submit r → P s.who) → Fair P (run j l) := by
  induction l with
  | nil => intro j h _; exact h
  | cons s l ih =>
    intro j h hl
    exact ih (step j s) (fair_step P j s h (hl s (by simp))) (fun t ht => hl t (by simp [ht]))

/-- Nobody can cheat alone.
1. Once the work is handed in, the buyer and strangers cannot get the money back, whatever they do.
   Only the worker or the arbiter can end the job with a refund.
2. As long as the chosen worker has handed in nothing, nobody can make the program pay. -/
theorem no_cheating (buyer arbiter amount deadline now : Nat)
    (h : canOpen buyer arbiter amount deadline now) (before after : List Step) :
    let j := run (start buyer arbiter amount deadline) before
    (j.status = .submitted → (∀ s ∈ after, s.who ≠ j.worker ∧ s.who ≠ arbiter) →
      (run j after).status ≠ .refunded) ∧
    ((∀ s ∈ before, ∀ r, s.act = .submit r → s.who ≠ j.worker) → j.status ≠ .paid) := by
  refine ⟨?_, ?_⟩
  · intro hs hl hr
    have ha : (run (start buyer arbiter amount deadline) before).arbiter = arbiter :=
      run_arbiter before _
    have hh := handed_run _ arbiter after _ ⟨rfl, ha, Or.inl hs⟩ hl
    rcases hh.2.2 with h1 | h1 | h1 <;> rw [h1] at hr <;> cases hr
  · intro hn hp
    have hf := fair_run
      (fun w => ∃ s ∈ before, (∃ r, s.act = .submit r) ∧ s.who = w) before
      (start buyer arbiter amount deadline) (Or.inl rfl)
      (fun s hs r hr => ⟨s, hs, ⟨r, hr⟩, rfl⟩)
    rcases hf with h1 | h1 | h1 | ⟨s, hs, ⟨r, hr⟩, hw⟩
    · rw [h1] at hp; cases hp
    · rw [h1] at hp; cases hp
    · rw [h1] at hp; cases hp
    · exact hn s hs r hr hw

end Escrow.NoCheating
