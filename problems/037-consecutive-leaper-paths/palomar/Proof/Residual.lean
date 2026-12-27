module

public import Proof.Lozenge

@[expose] public section

namespace Thin.Gem
open ThinWrap Peel

-- When lengthening by two columns, first fill the old missing site.
-- The next three steps leave just the new last site on the lower row.
private theorem grow (r : Int) (hr : 1 ≤ r) :
    Rope (fun p => band r p ∧ p ≠ (2*r,2*r-1)) (1,0) (2*r-1,2*r) := by
  by_cases base : r = 1
  · subst r
    have first := (point (1,0)).join (point (0,1))
      (by rintro ⟨x,y⟩; simp only [Prod.mk.injEq]; omega)
      (by simp only [diag]; omega)
    have full := first.join (point (1,2))
      (by rintro ⟨x,y⟩; simp only [Prod.mk.injEq]; omega)
      (by simp only [diag]; omega)
    refine full.same ?_ rfl (by simp only [Prod.mk.injEq] <;> omega)
    rintro ⟨x,y⟩
    simp only [band,site,Ne,Prod.mk.injEq]
    omega
  have prev := grow (r-1) (by omega)
  have filled := prev.join (point (2*r-2,2*r-3))
    (by rintro ⟨x,y⟩; simp only [Ne,Prod.mk.injEq]; omega)
    (by simp only [diag]; omega)
  have low := filled.join (point (2*r-1,2*r-2))
    (by rintro ⟨x,y⟩; simp only [band,site,Prod.mk.injEq]; omega)
    (by simp only [diag]; omega)
  have high := low.join (point (2*r-2,2*r-1))
    (by rintro ⟨x,y⟩; simp only [band,site,Prod.mk.injEq]; omega)
    (by simp only [diag]; omega)
  have full := high.join (point (2*r-1,2*r))
    (by rintro ⟨x,y⟩; simp only [band,site,Prod.mk.injEq]; omega)
    (by simp only [diag]; omega)
  refine full.same ?_ rfl rfl
  rintro ⟨x,y⟩
  simp only [band,site,Ne,Prod.mk.injEq]
  omega
termination_by r.toNat
decreasing_by omega

theorem band_open {r : Int} (hr : 3 ≤ r) :
    Rope (fun p => band r p ∧ p ≠ (2*r,2*r-1)) (1,0) (2*r-1,2*r) :=
  grow r (by omega)

end Thin.Gem
