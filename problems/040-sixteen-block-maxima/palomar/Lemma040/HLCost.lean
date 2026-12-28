module

public import Lemma040.PLList
public import Lemma040.RPDefs
public import Lemma040.HSValue

@[expose] public section

namespace HighLiteral16
open Heavy16 Heavy16.Price Finset Prefix16
set_option autoImplicit false

/-- The original label i receives the price of its image in the packed row. -/
def pull (e : Equiv.Perm Nat) (q : List Nat) : Rates := fun i => q[e i]?.getD 0

private theorem reprice (e : Equiv.Perm Nat) (q : List Nat) (S : Mask) :
    cost (pull e q) S = ∑ j ∈ S.image e, q[j]?.getD 0 := by
  unfold cost pull
  rw [Finset.sum_image e.injective.injOn]

private theorem board_sum (f : Nat → Nat) :
    (∑ i ∈ range 16, f i) = ((List.range 16).map f).sum := by
  have eq : (List.range 16).toFinset = range 16 := by
    ext i
    simp
  rw [← eq, List.sum_toFinset f List.nodup_range]

theorem total {e : Equiv.Perm Nat} {q : List Nat} (fix : Prefix16.fixes e)
    (len : q.length = 16) : spend (pull e q) = q.sum := by
  have board : (range 16).image e = range 16 := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact inside fix j hj
    · intro hi
      exact mem_image.mpr ⟨e.symm i,inside (fixed_symm fix) i hi,e.apply_symm_apply i⟩
  have entries : (List.range q.length).map (fun i => q[i]?.getD 0) = q := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      rw [List.getElem_map, List.getElem_range]
      exact congrArg (fun o : Option Nat => o.getD 0)
        (List.getElem?_eq_getElem hi : q[i]? = some q[i])
  change cost (pull e q) (range 16) = q.sum
  rw [reprice, board, board_sum, ← len, entries]

theorem at_mask {e : Equiv.Perm Nat} (q : List Nat) {x : Nat} {S : Mask}
    (repr : Prefix16.cells x = S.image e) :
    cost (pull e q) S = Cov.HighSuffix.value q x := by
  rw [reprice, ← repr, cells, Finset.sum_filter, board_sum, Cov.HighSuffix.value]

end HighLiteral16
