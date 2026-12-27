import FourEquality
import FourLiteral

namespace AbelianFour.Stability.Level
open AbelianTriple AbelianFour.Literal Finset

abbrev Board := Point × ℤ

def layer (h : ℤ) (A : Finset Point) : Finset Board :=
  A.image (fun x => (x,h))

lemma layer_height {h : ℤ} {A : Finset Point} {x : Board} (hx : x ∈ layer h A) :
    x.2 = h := by
  unfold layer at hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  rfl

lemma layer_free {A : Finset Point} (h : ℤ) (ap : Free A) : Free (layer h A) := by
  intro x hx y hy z hz e
  unfold layer at hx hy hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  have eq : u + w = v + v := congrArg (Prod.fst : Board → Point) e
  obtain ⟨uv,vw⟩ := ap u hu v hv w hw eq
  exact ⟨Prod.ext uv rfl,Prod.ext vw rfl⟩

lemma layer_card (h : ℤ) (A : Finset Point) : (layer h A).card = A.card := by
  unfold layer
  apply card_image_of_injective
  intro x y e
  exact congrArg (Prod.fst : Board → Point) e

lemma layer_sums (h : ℤ) (A B : Finset Point) :
    (sums (layer h A) (layer 0 B)).card = (sums A B).card := by
  have hs : sums (layer h A) (layer 0 B) = layer h (sums A B) := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sums.mp hz
      unfold layer at hu hv ⊢
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨x+y,mem_sums.mpr ⟨x,hx,y,hy,rfl⟩,
        Prod.ext rfl (add_zero h).symm⟩
    · intro hz
      unfold layer at hz ⊢
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_sums.mp hw
      exact mem_sums.mpr ⟨(x,h),mem_image.mpr ⟨x,hx,rfl⟩,
        (y,0),mem_image.mpr ⟨y,hy,rfl⟩,Prod.ext rfl (add_zero h)⟩
  rw [hs,layer_card]

end AbelianFour.Stability.Level
