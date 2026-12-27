module

public import Lemma038.FourFibresPlane
public import Lemma038.FourFibresFree

@[expose] public section

/-! A progression of occupied cosets lifts with any chosen middle row.
    Nothing requires the two endpoint cosets to be different. -/
namespace AbelianFour
open AbelianTriple
variable {G : Type*} [AddCommGroup G] {S : Finset G} {a b : G}

namespace Fibre

lemma shift_arm {z x : G} (hz : ∀ y : G, InH a b (y-z) → (y ∈ S ↔ Arm a b (y-z)))
    (hx : Arm a b x) : z+x ∈ S := by
  have h : Arm a b (z+x-z) := by rwa [show z+x-z = x by abel]
  exact (hz _ (arm_mem h)).mpr h

/-- Replacing representatives by any number of points of their cosets
    preserves the full progression condition in the quotient. -/
lemma quotient_cover {U : Finset G} (pl : Plane a b) (q : QuotFree S a b)
    (cover : ∀ x ∈ U, ∃ r ∈ S, InH a b (x-r)) : QuotFree U a b := by
  intro x hx y hy z hz h
  obtain ⟨r,hr,hx'⟩ := cover x hx
  obtain ⟨s,hs,hy'⟩ := cover y hy
  obtain ⟨t,ht,hz'⟩ := cover z hz
  have path : InH a b (r+t-(s+s)) := by
    rw [show r+t-(s+s) = (x+z-(y+y)) - ((x-r)+(z-t)-((y-s)+(y-s))) by abel]
    exact hsub pl h (hsub pl (hadd pl hx' hz') (hadd pl hy' hy'))
  obtain ⟨rs,st⟩ := q r hr s hs t ht path
  constructor
  · rw [show x-y = (x-r)+(r-s)-(y-s) by abel]
    exact hsub pl (hadd pl hx' rs) hy'
  · rw [show y-z = (y-s)+(s-t)-(z-t) by abel]
    exact hsub pl (hadd pl hy' st) hz'

theorem lift_middle (pl : Plane a b) (cr : Crosses S a b)
    {x y z : G} (hx : x ∈ S) (hz : z ∈ S) (h : InH a b (x+z-(y+y))) :
    ∃ r ∈ S, ∃ s ∈ S, r+s = y+y ∧ InH a b (x-r) ∧ InH a b (s-z) := by
  obtain ⟨p,hp,fp⟩ := cr x hx
  obtain ⟨q,hq,fq⟩ := cr z hz
  have d : InH a b (y+y-(p+q)) := by
    rw [show y+y-(p+q) = (x-p)+(z-q)-(x+z-(y+y)) by abel]
    exact hsub pl (hadd pl (arm_mem hp) (arm_mem hq)) h
  obtain ⟨u,v,hu,hv,e⟩ := arm_sum pl d
  refine ⟨p+u,shift_arm fp hu,q+v,shift_arm fq hv,?_,?_,?_⟩
  · rw [show p+u+(q+v) = u+v+(p+q) by abel,e,sub_add_cancel]
  · rw [show x-(p+u) = x-p-u by abel]
    exact hsub pl (arm_mem hp) (arm_mem hu)
  · rw [show q+v-z = v-(z-q) by abel]
    exact hsub pl (arm_mem hv) (arm_mem hq)

end Fibre
open Fibre

theorem quotient_iff (pl : Plane a b) (cr : Crosses S a b) :
    Free S ↔ QuotFree S a b := by
  constructor
  · intro free x hx y hy z hz h
    obtain ⟨r,hr,s,hs,e,r1,s1⟩ := lift_middle pl cr hx hz h
    obtain ⟨hry,hys⟩ := free r hr y hy s hs e
    exact ⟨hry ▸ r1,hys.symm ▸ s1⟩
  · intro q x hx y hy z hz e
    obtain ⟨hxy,hyz⟩ := q x hx y hy z hz (by rw [e,sub_self]; exact hzero a b)
    obtain ⟨v,hyv,fv⟩ := cr y hy
    have h1 : InH a b (x-v) := by
      rw [show x-v = (x-y)+(y-v) by abel]
      exact hadd pl hxy (arm_mem hyv)
    have h2 : InH a b (z-v) := by
      rw [show z-v = (y-v)-(y-z) by abel]
      exact hsub pl (arm_mem hyv) hyz
    have path : (x-v)+(z-v) = (y-v)+(y-v) := by
      rw [show (x-v)+(z-v) = x+z-(v+v) by abel,e]
      abel
    obtain ⟨l,r⟩ := arm_free pl ((fv x h1).mp hx) hyv ((fv z h2).mp hz) path
    exact ⟨sub_left_inj.mp l,sub_left_inj.mp r⟩

end AbelianFour
