module

public import Lemma040.Setup

@[expose] public section

namespace Heavy.Global
open Column Finset
set_option autoImplicit false

private theorem sum_rows {ys : List Nat} (distinct : (ys.map cells).Nodup)
    (w : Finset Nat → Nat) (v : Nat → Nat) (eqv : ∀ x, v x = w (cells x)) :
    (∑ S ∈ fam ys, w S) = (ys.map v).sum := by
  have e : w ∘ cells = v := funext fun x => (eqv x).symm
  rw [fam, List.sum_toFinset _ distinct, List.map_map, e]

/-- The required extra fours and the actual remaining fours partition the
non-root fours. Each deficit is charged once, even when prices coincide. -/
theorem invoice {F : List Nat} {s : Frame} {P : Family} {xs : List Nat} {q : Quote}
    {req exc : List Nat} {r first : Nat} (hF : Root F) (hs : Fits F s)
    (pos : Has F s P) (rest : Rest F s P xs)
    (price : PriceFacts F s.fours req exc q r first) (credit : Covered F s q xs)
    (big : ∀ S ∈ P, 5 ≤ S.card → q.d ≤ total (fun i => q.p[i]?.getD 0) S + q.ell) :
    Priced (fam F) P := by
  let a : Nat → Nat := fun i => q.p[i]?.getD 0
  have value : ∀ x, q.value x = total a (cells x) := price.physical
  refine ⟨a, q.d, q.ell, price.positive, price.strict, ?_, big, ?_⟩
  · intro S hS
    obtain ⟨x, hx, rfl⟩ := in_fam.mp hS
    rw [← value x]
    exact price.listed x hx
  · have sub : fam s.fours ⊆ fours P \ fam F := by
      intro S hS
      refine mem_sdiff.mpr ⟨in_fours.mpr ?_, hs.apart S hS⟩
      obtain ⟨x, hx, rfl⟩ := in_fam.mp hS
      exact ⟨pos x (by simp [Frame.need, hx]), (count_card x).symm.trans (hs.size x hx)⟩
    have deficits (ys : List Nat) (nd : (ys.map cells).Nodup) :
        (∑ S ∈ fam ys, (q.d - total a S)) = loss q.value q.d ys :=
      sum_rows nd (fun S => q.d - total a S) (fun x => q.d - q.value x)
        (fun x => congrArg (fun n => q.d - n) (value x))
    rw [← sum_sdiff sub, ← rest.exactRows, deficits xs rest.distinct,
      deficits s.fours hs.distinct, sum_rows hF.distinct (total a) q.value value,
      Nat.add_comm (loss q.value q.d xs), ← Nat.add_assoc]
    exact credit

end Heavy.Global
