module

public import WindowLayout

@[expose] public section

namespace Splice.Windows

theorem last_out {d w : Nat} {a : P} {xs : List P} (h : chain d w a xs) (i : Nat)
    (hi : i < (a :: xs).length) (endpt : i+1 = (a :: xs).length) :
    ¬inside d w (a :: xs)[i].2 := by
  induction xs generalizing a i with
  | nil =>
    have e : i = 0 := by simp at endpt; omega
    subst i
    exact h
  | cons b xs ih =>
    rw [chain] at h
    cases i with
    | zero => simp at endpt
    | succ i => exact ih h.2 i (by simpa using hi) (by simpa using endpt)

theorem adjacent {d w : Nat} {a : P} {xs : List P} (h : chain d w a xs) (i : Nat)
    (hi : i+1 < (a :: xs).length) :
    contact d w (a :: xs)[i] (a :: xs)[i+1] := by
  induction xs generalizing a i with
  | nil => simp at hi
  | cons b xs ih =>
    rw [chain] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (by simpa using hi)

abbrev Flags (w : Nat) := Fin w → Bool

def changeAt {w : Nat} (d : Nat) (s : Flags w) (p : P) : P :=
  if h : inside d w p.2 then
    if p.1 = 1 ∧ s ⟨p.2-d,by unfold inside at h; omega⟩ = true then (5,p.2) else p
  else p

def original (d w : Nat) (p : P) : P :=
  if inside d w p.2 ∧ p.1 = 5 then (1,p.2) else p

theorem decode {d w : Nat} {p : P} (s : Flags w) (hf : inside d w p.2 → p.1 ≠ 5) :
    original d w (changeAt d s p) = p := by
  unfold changeAt
  split
  · rename_i h
    split
    · rename_i he
      simp only [original,h,true_and,ite_true]
      exact Prod.ext he.1.symm rfl
    · simp [original,h,hf h]
  · rename_i h
    simp [original,h]

theorem bounds {n d w : Nat} {p : P} (s : Flags w) (h : p.1 < 7 ∧ p.2 < n) :
    (changeAt d s p).1 < 7 ∧ (changeAt d s p).2 < n := by
  unfold changeAt
  split
  · split
    · exact ⟨show 5 < 7 by decide,h.2⟩
    · exact h
  · exact h

theorem eitherRow {w : Nat} (d : Nat) (s : Flags w) (p : P) :
    changeAt d s p = p ∨
      (inside d w p.2 ∧ p.1 = 1 ∧ changeAt d s p = (5,p.2)) := by
  unfold changeAt
  split
  · rename_i h
    split
    · rename_i e
      exact .inr ⟨h,e.1,rfl⟩
    · exact .inl rfl
  · exact .inl rfl

theorem keeps_step {d w : Nat} {p r : P} (s : Flags w) (c : contact d w p r)
    (legal : step p r = true) : step (changeAt d s p) (changeAt d s r) = true := by
  simp only [step,decide_eq_true_eq] at legal ⊢
  rcases eitherRow d s p with e | ⟨hp,ap,ep⟩
  · rw [e]
    rcases eitherRow d s r with u | ⟨hr,ar,er⟩
    · rw [u]
      exact legal
    · have := c.2 hr ar
      rw [er]
      simp only
      omega
  · have er := c.1 hp ap
    rcases eitherRow d s r with u | ⟨_,ar,_⟩
    · rw [ep,u]
      simp only
      omega
    · omega

theorem chosen {w : Nat} (d : Nat) (s : Flags w) (j : Fin w) :
    (changeAt d s (1,d+j.val)).1 = if s j then 5 else 1 := by
  have h : inside d w (d+j.val) := by unfold inside; omega
  simp [changeAt,h]
  cases s j <;> rfl

#print axioms keeps_step
end Splice.Windows
