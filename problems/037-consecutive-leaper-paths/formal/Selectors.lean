module

public import Shadow

@[expose] public section

namespace Thin.Gem
open ThinWrap

variable {r : Int} {p q : V}

-- The replacement on either outer edge has a low corner with positive
-- row. Its twin is high in both coordinates and past the row of tip B.
private theorem replacement (hr : 3 ≤ r) (odd : r%2 ≠ 0) (h : validKey r p)
    (row : 0 < (stair r p).1) (col : (stair r p).2 < r) : usable r p := by
  have lo := (stair_data hr h).1.2.2.1
  refine ⟨h,?_⟩
  simp only [spare,twin,ite_eq_left col,tipA,ite_eq_right odd,tipB,Ne,Prod.mk.injEq]
  omega

private theorem last_column (hr : 3 ≤ r) (odd : r%2 ≠ 0) {i : Int}
    (lo : 0 ≤ i) (hi : i < r) :
    usable r (if i%2=0 then (r,i) else (i,r)) := by
  split
  · have off : ¬ (r+i)%2 = 0 := by omega
    have h : validKey r (r,i) := by
      simp only [validKey,matrix,source,ite_eq_right odd,ite_eq_right off]; omega
    have a : ahead r (r,i) = (r-1,i+1) := by
      simp only [ahead,ite_eq_right odd,ite_eq_right off]
      apply Prod.ext <;> dsimp only <;> omega
    have s : stair r (r,i) = (r-1,i) := by
      simp only [stair,a,Prod.mk.injEq]; split <;> omega
    exact replacement hr odd h (by rw [s]; dsimp only; omega) (by rw [s]; exact hi)
  have onDiag : (i+r)%2 = 0 := by omega
  have h : validKey r (i,r) := by
    simp only [validKey,matrix,source,ite_eq_right odd,ite_eq_left onDiag]; omega
  have a : ahead r (i,r) = (i+1,r-1) := by
    simp only [ahead,ite_eq_right odd,ite_eq_left onDiag]
    apply Prod.ext <;> dsimp only <;> omega
  have s : stair r (i,r) = (i,r-1) := by
    simp only [stair,a,Prod.mk.injEq]; split <;> omega
  exact replacement hr odd h (by rw [s]; dsimp only; omega) (by rw [s]; dsimp only; omega)

theorem index_ok (hr : 3 ≤ r) (hp : below r p) : usable r (indexPoint r p) := by
  unfold below at hp
  have h : validKey r p := by
    refine ⟨by unfold matrix; omega,?_⟩
    unfold source
    split
    · omega
    split <;> omega
  unfold indexPoint
  split
  · exact last_column hr (by omega) hp.1 hp.2.1
  refine ⟨h,?_⟩
  by_cases even : r%2 = 0
  · have s : stair r p = (p.1,p.2+(2*r+1)) := by
      simp only [stair,ahead,ite_eq_left even,Prod.mk.injEq]; split <;> omega
    have col : (spare r p).2 = p.2 := by
      simp only [spare,twin,s]; split <;> omega
    simp only [Ne,Prod.ext_iff,tipA,ite_eq_left even,tipB,col]
    omega
  -- For an untouched odd-step column, either reserved tip would force
  -- the original corner column to be r-1 or 3r. Neither jump can reach it.
  have near := (stair_data hr h).2.2.2.1
  simp only [hop,centre,gap] at near
  have safe : (stair r p).2 ≠ r-1 ∧ (stair r p).2 ≠ 3*r := by omega
  simp only [spare,twin,tipA,ite_eq_right even,tipB,Ne,Prod.mk.injEq]
  split <;> omega

theorem index_inj (hp : below r p) (hq : below r q)
    (eq : indexPoint r p = indexPoint r q) : p = q := by
  let back (z : V) := if z.1 = r then (z.2,r-1) else if z.2 = r then (z.1,r-1) else z
  have recover (x : V) (h : below r x) : back (indexPoint r x) = x := by
    unfold below at h
    have a : x.1 ≠ r := by omega
    have b : x.2 ≠ r := by omega
    unfold indexPoint
    split
    · have pair : (x.1,r-1) = x := Prod.ext rfl (by change r-1 = x.2; omega)
      split
      · dsimp only [back]
        rw [ite_eq_left rfl]
        exact pair
      dsimp only [back]
      rw [ite_eq_right a,ite_eq_left rfl]
      exact pair
    dsimp only [back]
    rw [ite_eq_right a,ite_eq_right b]
  exact (recover p hp).symm.trans ((congrArg back eq).trans (recover q hq))

end Thin.Gem
