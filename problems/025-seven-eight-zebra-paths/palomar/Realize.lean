module

public import Splice
public import Path

@[expose] public section

namespace Splice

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

private theorem move_of_step {r n : Nat} {a b : Zebra.Cell r n}
    (h : step (a.1.val,a.2.val) (b.1.val,b.2.val) = true) : Zebra.Move a b := by
  simp only [step,decide_eq_true_eq] at h
  let d := fun (u v : Nat) => max u v - min u v
  change (d a.1.val b.1.val = 2 ∧ d a.2.val b.2.val = 3) ∨
    (d a.1.val b.1.val = 3 ∧ d a.2.val b.2.val = 2)
  unfold d
  omega

theorem to_board {r n m d k : Nat} {a : P} {xs : List P} (h : Fits r n d k a xs)
    (len : (a :: xs).length = m) : Zebra.HasZebraPath r n m := by
  subst m
  obtain ⟨bound,nd,leg,_⟩ := h
  let p := a :: xs
  let f : Fin p.length → Zebra.Cell r n := fun i =>
    let hb := bound _ (List.get_mem p i)
    (⟨(p.get i).1,hb.1⟩,⟨(p.get i).2,hb.2⟩)
  refine ⟨f,?_,?_⟩
  · intro i j e
    apply List.nodup_iff_injective_get.mp nd
    exact Prod.ext (congrArg (fun x : Zebra.Cell r n => x.1.val) e)
      (congrArg (fun x : Zebra.Cell r n => x.2.val) e)
  · intro i j hij
    apply move_of_step
    change step p[i.val] p[j.val] = true
    obtain ⟨v,hv⟩ := j
    change v = i.val+1 at hij
    subst v
    exact legal_at leg i.val hv

theorem extend_board {r n m d k : Nat} {a : P} {xs : List P} (h : Fits r n d k a xs)
    (len : (a :: xs).length = m) (q : Nat) :
    Zebra.HasZebraPath r (n + 6*q) (m + k*q) := by
  obtain ⟨b,ys,hb,hy⟩ := repeat_insert h q
  exact to_board hb (by rw [List.length_cons] at len ⊢; omega)

#print axioms extend_board
end Splice
