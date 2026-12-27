import Masks

namespace Rim
open Interval

instance (q : Nat) : Decidable (smallBit q) := by unfold smallBit; infer_instance
instance (q : Nat) : Decidable (twoBit q) := by unfold twoBit; infer_instance
instance (q : Nat) : Decidable (normal q) := by unfold normal; infer_instance

def occurs (q j : Nat) := q / 2^j % 2 = 1
instance (q j : Nat) : Decidable (occurs q j) := by unfold occurs; infer_instance

def codes (q j : Nat) : Bool := decide (
    (normal q ∨ twoBit q) → occurs q j →
    (Five.small 3 (q-2^j) ∨ Five.small 5 (q-2^j)) →
    ((q=15 ∧ twoBit (q-2^j)) ∨ (twoBit q ∧ smallBit (q-2^j))))

theorem transitions : (List.range 64).all (fun q => (List.range 5).all (codes q)) := by
  decide +kernel

theorem nextStep (q : Nat) (b : twoBit q) : ∃ j, j<3 ∧ occurs q j ∧ smallBit (q-2^j) := by
  rcases b with rfl|rfl|rfl
  · exact ⟨0,by decide⟩
  · exact ⟨2,by decide⟩
  · exact ⟨2,by decide⟩

variable {a c x : Nat} {P : Board}

theorem hasQ (s : Size a c) (j : Nat) (v : j<6) :
    P (a-3+j) ↔ occurs (back a P) j := by
  unfold occurs
  rw [← backSpec s P j v]
  rcases digit P (a-3+j) with ⟨h,d⟩|⟨h,d⟩ <;> simp [h,d]

theorem keyCheck (s : Size a c) (f : front P = 3 ∨ front P = 5)
    (h : a-3≤x) (t : x<a+2) (p : P x) (b : normal (back a P) ∨ twoBit (back a P))
    (ok : Five.small (front (cut a c P x)) (back a (cut a c P x))) :
    (back a P=15 ∧ twoBit (back a (cut a c P x))) ∨
    (twoBit (back a P) ∧ smallBit (back a (cut a c P x))) := by
  have := s.width; have := s.offset
  let j := x-(a-3)
  have hj : j<5 := by unfold j; omega
  have eq : a-3+j=x := by unfold j; omega
  have v := (List.all_eq_true.mp transitions _ (List.mem_range.mpr (backBound P a)))
  have z := List.all_eq_true.mp v j (List.mem_range.mpr hj)
  unfold codes at z
  have e := eraseOne s j hj (P:=P) (eq.symm ▸ p)
  rw [eq] at e
  rw [e,frontEq s (by omega)] at ok
  rw [e]
  apply of_decide_eq_true z b
  · exact (hasQ s j (by omega)).mp (eq.symm ▸ p)
  rcases f with f|f
  · left; rwa [← f]
  · right; rwa [← f]

theorem terminalFlag (f : front P = 3 ∨ front P = 5) :
    bit P 0 + bit P 1 + bit P 2 = 2 := by
  have h1 := proper P 0; have h2 := proper P 1; have h3 := proper P 2
  unfold front at f
  omega

theorem terminalQuiet {x q : Nat} (f : x=3 ∨ x=5) (v : normal q ∨ twoBit q)
    (w : q=23 → x=3) : Five.small x q := by
  rcases f with rfl|rfl <;> rcases v with ((rfl|rfl)|rfl|rfl)|(rfl|rfl|rfl) <;>
    first | decide | exact False.elim (by have := w rfl; omega)

end Rim

