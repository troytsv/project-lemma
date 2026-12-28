module

public import Lemma040.C16Board
public import Lemma040.C16Weight
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Capacity16
open Finset
set_option autoImplicit false
set_option maxHeartbeats 650000

/-- An independent reader can test the five statements without using projections. -/
theorem weighted_iff (k v : Nat) (A : Finset (Finset Nat)) (w : Finset Nat → Nat) :
    Weighted k v A w ↔
      (∀ S ∈ A, S ⊆ range 16) ∧
      (∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty) ∧
      (∀ S ∈ A, 0 < w S) ∧
      (∑ S ∈ A, w S) = v ∧
      (∀ i ∈ range 16, (∑ S ∈ A, if i ∈ S then w S else 0) ≤ k) := by
  exact ⟨fun h => ⟨h.sub,h.meet,h.pos,h.total,h.cap⟩,
    fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

namespace Points
variable {v k : Nat}

/-- The original block numbers incident with the original point x. -/
def labels (B : Board v) (x : Fin v) : Finset Nat :=
  (univ.filter fun j : Fin 16 => x ∈ B j).image Fin.val

def family (B : Board v) : Finset (Finset Nat) := univ.image (labels B)

def copies (B : Board v) (S : Finset Nat) : Nat :=
  (univ.filter fun x : Fin v => labels B x = S).card

theorem incidence (B : Board v) (x : Fin v) (j : Fin 16) :
    j.val ∈ labels B x ↔ x ∈ B j := by
  constructor
  · intro h
    obtain ⟨i,a,b⟩ := mem_image.mp h
    have e : i = j := Fin.ext b
    exact e ▸ (mem_filter.mp a).2
  · intro h
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem occurs (B : Board v) (S : Finset Nat) :
    S ∈ family B ↔ 0 < copies B S := by
  constructor
  · intro h
    obtain ⟨x,a,e⟩ := mem_image.mp h
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨a,e⟩⟩
  · intro h
    obtain ⟨x,hx⟩ := card_pos.mp h
    exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

/-- Regroup any integer-valued statistic, retaining every original point ID. -/
theorem regroup (B : Board v) (f : Finset Nat → Nat) :
    (∑ S ∈ family B, copies B S * f S) = ∑ x : Fin v, f (labels B x) := by
  have seen : ∀ x ∈ univ, labels B x ∈ family B :=
    fun x hx => mem_image_of_mem (labels B) hx
  simpa only [copies,sum_const,Nat.nsmul_eq_mul] using sum_fiberwise_of_maps_to' seen f

theorem count (B : Board v) : (∑ S ∈ family B, copies B S) = v := by
  simpa only [mul_one,← card_eq_sum_ones,card_fin] using regroup B (fun _ => 1)

/-- For every label, including an unused label, the recovered load
    is the size of its original block. -/
theorem load (B : Board v) (j : Fin 16) :
    (∑ S ∈ family B, if j.val ∈ S then copies B S else 0) = (B j).card := by
  have e := regroup B (fun S => if j.val ∈ S then 1 else 0)
  simp only [incidence,mul_ite,mul_one,mul_zero] at e
  rw [e,← sum_filter,filter_mem_eq_inter,univ_inter,← card_eq_sum_ones]

private theorem common {B : Board v} (c : Cover k B) (two : 2 ≤ v) (x y : Fin v) :
    ∃ j, x ∈ B j ∧ y ∈ B j := by
  by_cases eq : x = y
  · subst y
    let z : Fin v := if x.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hz : x ≠ z := by
      intro e
      have h := congrArg Fin.val e
      dsimp [z] at h
      split at h <;> simp only at h <;> omega
    obtain ⟨j,a,_⟩ := c.2 x z hz
    exact ⟨j,a,a⟩
  · exact c.2 x y eq

theorem group {B : Board v} (c : Cover k B) (two : 2 ≤ v) :
    Weighted k v (family B) (copies B) := by
  refine ⟨?_,?_,fun S h => (occurs B S).mp h,count B,?_⟩
  · intro S hs
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr j.isLt
  · intro S hs T ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    obtain ⟨y,_,rfl⟩ := mem_image.mp ht
    obtain ⟨j,a,b⟩ := common c two x y
    exact ⟨j.val,mem_inter.mpr ⟨(incidence B x j).mpr a,(incidence B y j).mpr b⟩⟩
  · intro i hi
    let j : Fin 16 := ⟨i,mem_range.mp hi⟩
    exact (load B j).trans_le (c.1 j)

end Points

theorem weighted {k v : Nat} {B : Board v} (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (c : Cover k B) : Weighted k v (Points.family B) (Points.copies B) :=
  Points.group c (by omega)

end Capacity16
