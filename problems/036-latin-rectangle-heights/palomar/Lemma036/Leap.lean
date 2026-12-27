module

public import Lemma036.Travel

@[expose] public section

open Finset
namespace LatinGrid
variable {k n : ℕ}

abbrev Leap (k : ℕ) := Fin k × Bool

def span (d : Fin k) := d.val + 1

def phase (d : Fin k) (p : Fin n) : Bool := decide (p.val / span d % 2 = 0)

def step (a : Leap k) (p : Fin n) : Fin n :=
  ⟨if phase a.1 p = a.2 then
      if p.val + span a.1 < n then p.val + span a.1 else p.val
    else if span a.1 ≤ p.val then p.val - span a.1 else p.val, by split_ifs <;> omega⟩

theorem phase_change {p q : Fin n} {d : Fin k} (h : q.val = p.val + span d) :
    phase d p ≠ phase d q := by
  have hd : 0 < span d := Nat.succ_pos _
  unfold phase
  rw [h,Nat.add_div_right _ hd]
  simp only [ne_eq,decide_eq_decide]
  omega

theorem step_link (a : Leap k) (p q : Fin n) (h : q.val = p.val + span a.1)
    (hp : phase a.1 p = a.2) : step a p = q ∧ step a q = p := by
  have hq : phase a.1 q ≠ a.2 := by rw [← hp]; exact (phase_change h).symm
  constructor <;> apply Fin.ext <;> simp only [step,ite_eq_left hp,ite_eq_right hq] <;>
    split <;> omega

theorem step_twice (a : Leap k) : Function.Involutive (step (n:=n) a) := by
  intro p
  by_cases hp : phase a.1 p = a.2
  · by_cases hu : p.val + span a.1 < n
    · have H := step_link a p ⟨_,hu⟩ rfl hp
      rw [H.1,H.2]
    · have e : step a p = p := Fin.ext (by simp [step,hp,hu])
      rw [e,e]
  · by_cases hd : span a.1 ≤ p.val
    · let q : Fin n := ⟨p.val - span a.1,by omega⟩
      have h : p.val = q.val + span a.1 := (Nat.sub_add_cancel hd).symm
      have hneq := phase_change h
      have hq : phase a.1 q = a.2 := by
        revert hneq hp
        cases phase a.1 q <;> cases phase a.1 p <;> cases a.2 <;> decide
      have H := step_link a q p h hq
      rw [H.2,H.1]
    · have e : step a p = p := Fin.ext (by simp [step,hp,hd])
      rw [e,e]

def motion (a : Leap k) : Equiv.Perm (Fin n) :=
  ⟨step a,step a,step_twice a,step_twice a⟩

def shaken (P : Layout k n) (ω : Fin k → Leap k) : Layout k n :=
  fun i => (P i).trans (motion (ω i))

theorem span_le (d : Fin k) : span d ≤ k := d.isLt

theorem step_bound (a : Leap k) (p : Fin n) :
    (step a p).val ≤ p.val + k ∧ p.val ≤ (step a p).val + k := by
  have h := span_le a.1
  simp only [step]
  split_ifs <;> omega

def inside (k : ℕ) (p : Fin n) : Prop := k ≤ p.val ∧ p.val + k < n

instance (p : Fin n) : Decidable (inside k p) := by unfold inside; infer_instance

theorem step_interior (a : Leap k) {p : Fin n} (hp : inside k p) :
    (step a p).val = if phase a.1 p = a.2 then p.val + span a.1 else p.val - span a.1 := by
  have h := span_le a.1
  unfold inside at hp
  simp only [step]
  split_ifs <;> omega

theorem step_inj {p : Fin n} (hp : inside k p) :
    Function.Injective (fun a : Leap k => step a p) := by
  rintro ⟨d,b⟩ ⟨e,c⟩ h
  have eq := congrArg Fin.val h
  rw [step_interior _ hp,step_interior _ hp] at eq
  have hpk := hp.1
  have de : d = e := by
    simp only [span] at eq
    split_ifs at eq <;> omega
  subst e
  simp only [span] at eq
  have bc : b = c := by
    revert eq
    cases b <;> cases c <;> cases phase d p <;> simp <;> omega
  rw [bc]

end LatinGrid
