module

public import Dihedral007.Problem007
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

namespace Dihedral014

abbrev Z := ZMod 121
abbrev F := ZMod 11
def red : Z →+* F := ZMod.castHom (by decide : 11 ∣ 121) F

private theorem multiple (x : Z) (hx : x ≠ 0) (h : red x = 0) :
    ∃ w : Z, red w ≠ 0 ∧ 11 * w = x := by
  revert x
  decide +kernel

private theorem units (y : Z) (h : red y ≠ 0) : y⁻¹ * y = 1 := by
  revert y
  decide +kernel

private theorem eleven_const (a b : Z) (h : red a = red b) : 11 * a = 11 * b := by
  revert a b
  decide +kernel

def FullClasses (B : Finset Z) := ∀ q : F, ∃ b ∈ B, red b = q
def OffCovered (B : Finset Z) := ∀ q : Z, red q ≠ 0 → ∃ a ∈ B, ∃ b ∈ B, a - b = q

/-- Normalize two elements in the duplicated residue class to 0 and 11 and
one element of another class to 1, using one affine automorphism. -/
theorem anchor {B : Finset Z} (size : B.card = 12) (classes : FullClasses B)
    (covers : OffCovered B) :
    ∃ C : Finset Z, C.card = 12 ∧ FullClasses C ∧ OffCovered C ∧
      (0 : Z) ∈ C ∧ (11 : Z) ∈ C ∧ (1 : Z) ∈ C := by
  classical
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun v : B => red v.val) (by simp [Fintype.card_coe, size, ZMod.card])
  have hne : b.val - a.val ≠ 0 := by
    intro h
    exact hab (Subtype.ext (sub_eq_zero.mp h).symm)
  have rh : red (b.val - a.val) = 0 := by simp [he]
  obtain ⟨w,hw,hw'⟩ := multiple _ hne rh
  obtain ⟨c,hc,hr⟩ := classes (red a.val + red w)
  let u : Z := c - a.val
  have hu : red u = red w := by simp [u,hr]
  have hunit := units u (hu ▸ hw)
  have eleven : 11*u = b.val - a.val := (eleven_const _ _ hu).trans hw'
  let f : Z → Z := fun x => u⁻¹ * (x - a.val)
  have lin (x y : Z) : f x - f y = u⁻¹*(x-y) := by dsimp [f]; ring
  have recover (x : Z) : u * f x = x - a.val := by
    simp [f, ← mul_assoc, mul_comm u u⁻¹, hunit]
  have inj : Function.Injective f := by
    intro x y h
    have := congrArg (u * ·) h
    simpa only [recover, sub_left_inj] using this
  refine ⟨B.image f, (Finset.card_image_of_injective _ inj).trans size, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨d,hd,hd'⟩ := classes (red a.val + red u * t)
    refine ⟨f d,Finset.mem_image_of_mem _ hd,?_⟩
    have hred : red u⁻¹ * red u = 1 := by rw [← map_mul, hunit, map_one]
    simp [f,hd', ← mul_assoc, hred]
  · intro t ht
    have hd : red (u*t) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hu ▸ hw) ht
    obtain ⟨x,hx,y,hy,hxy⟩ := covers (u*t) hd
    exact ⟨f x, Finset.mem_image_of_mem _ hx, f y, Finset.mem_image_of_mem _ hy,
      by rw [lin, hxy, ← mul_assoc, hunit, one_mul]⟩
  · exact Finset.mem_image.mpr ⟨a.val,a.property,by simp [f]⟩
  · refine Finset.mem_image.mpr ⟨b.val,b.property,?_⟩
    change u⁻¹ * (b.val - a.val) = 11
    rw [← eleven]
    calc _ = 11 * (u⁻¹ * u) := by ring
         _ = _ := by rw [hunit,mul_one]
  · exact Finset.mem_image.mpr ⟨c,hc,hunit⟩

end Dihedral014
