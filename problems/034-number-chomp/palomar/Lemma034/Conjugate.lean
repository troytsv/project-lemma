module

public import Lemma034.Multiples
public import Lemma034.Totals

@[expose] public section

namespace Chomp.Numbers

inductive Losing (S : Pool) : Pool → Prop
  | node {U : Pool} (answer : Nat → Nat)
      (valid : ∀ x, safe U x → safe (remove S U x) (answer x))
      (step : ∀ x, safe U x → Losing S (remove S (remove S U x) (answer x))) : Losing S U

variable {S U : Pool} {x : Nat}

theorem Losing.make (h : ∀ x, safe U x →
    ∃ y, safe (remove S U x) y ∧ Losing S (remove S (remove S U x) y)) : Losing S U := by
  classical
  let r := fun x => if e : safe U x then (h x e).choose else 0
  apply Losing.node r
  · intro z a; simpa only [r,dite_eq_left a] using (h z a).choose_spec.1
  · intro z a; simpa only [r,dite_eq_left a] using (h z a).choose_spec.2

theorem Losing.reply (l : Losing S U) (a : safe U x) :
    ∃ y, safe (remove S U x) y ∧ Losing S (remove S (remove S U x) y) := by
  cases l with
  | node r u v => exact ⟨_,u _ a,v _ a⟩

end Chomp.Numbers
