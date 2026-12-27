module

public import Proof.Shadow

@[expose] public section
namespace Thin.Gem
open ThinWrap

variable {r : Int} {p q : V}

theorem spare_inj (hr : 3≤r) (a : validKey r p) (b : validKey r q)
    (e : spare r p=spare r q) : p=q := by
  obtain ⟨x,_,w,_⟩ := stair_data hr a
  obtain ⟨y,_,z,_⟩ := stair_data hr b
  unfold within at x y
  unfold medial at w z
  apply stair_inj hr a b
  simp only [spare,twin,Prod.mk.injEq] at e
  apply Prod.ext <;> split at e <;> split at e <;> omega

theorem spare_ok (hr : 3≤r) (a : validKey r p) :
    within r (spare r p) ∧ ¬avoid r (spare r p) := by
  obtain ⟨x,g,w,_⟩ := stair_data hr a
  unfold within at x
  unfold medial at w
  simp only [spare,twin,within,avoid,medial]
  split <;> omega

theorem spare_step (hr : 3≤r) (a : validKey r p) (inb : within r q)
    (h : hop r (stair r p) q) : hop r (spare r p) q := by
  obtain ⟨x,g,w,_⟩ := stair_data hr a
  unfold within at x inb
  unfold medial at w
  unfold hop gap at h
  simp only [spare,twin,hop,gap]
  split <;> omega

end Thin.Gem
