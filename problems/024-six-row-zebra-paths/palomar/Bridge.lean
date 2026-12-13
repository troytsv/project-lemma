module

public import Seed
public import Path

@[expose] public section

namespace Strip

theorem legal_at {a : P} {xs : List P} (h : legal a xs = true) (i : Nat)
    (hi : i+1 < (a :: xs).length) :
    step (a :: xs)[i] (a :: xs)[i+1] = true := by
  induction xs generalizing a i with
  | nil => simp at hi
  | cons b xs ih =>
    simp only [legal,Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (by simpa using hi)

private theorem move_of_step {n : Nat} {a b : Zebra.Cell 6 n}
    (h : step (a.1.val,a.2.val) (b.1.val,b.2.val) = true) : Zebra.Move a b := by
  simp only [step,decide_eq_true_eq] at h
  let d := fun (u v : Nat) => max u v - min u v
  change (d a.1.val b.1.val = 2 ∧ d a.2.val b.2.val = 3) ∨
    (d a.1.val b.1.val = 3 ∧ d a.2.val b.2.val = 2)
  unfold d
  omega

theorem to_board {n m : Nat} {a : P} {xs : List P} (h : Fits n a xs)
    (len : (a :: xs).length = m) : Zebra.HasZebraPath 6 n m := by
  subst m
  obtain ⟨bound,nd,leg,_⟩ := h
  let p := a :: xs
  let f : Fin p.length → Zebra.Cell 6 n := fun i =>
    let hb := bound _ (List.get_mem p i)
    (⟨(p.get i).1,hb.1⟩,⟨(p.get i).2,hb.2⟩)
  refine ⟨f,?_,?_⟩
  · intro i j e
    apply List.nodup_iff_injective_get.mp nd
    exact Prod.ext (congrArg (fun x : Zebra.Cell 6 n => x.1.val) e)
      (congrArg (fun x : Zebra.Cell 6 n => x.2.val) e)
  · intro i j hij
    apply move_of_step
    change step p[i.val] p[j.val] = true
    obtain ⟨v,hv⟩ := j
    change v = i.val+1 at hij
    subst v
    exact legal_at leg i.val hv

theorem extend_board {n m : Nat} {a : P} {xs : List P} (h : Fits n a xs)
    (len : (a :: xs).length = m) (q : Nat) :
    Zebra.HasZebraPath 6 (n + 12*q) (m + 72*q) := by
  obtain ⟨b,ys,hb,hy⟩ := repeat_insert h q
  exact to_board hb (by rw [List.length_cons] at len ⊢; omega)

theorem attained (q : Nat) : Zebra.HasZebraPath 6 (20 + 12*q) (117 + 72*q) :=
  extend_board seed (by decide) q

#print axioms to_board
#print axioms extend_board
#print axioms attained
end Strip
