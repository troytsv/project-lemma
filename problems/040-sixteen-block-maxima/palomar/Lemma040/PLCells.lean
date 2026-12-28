module

public import Lemma040.Transport
public import Lemma040.HSDefs

@[expose] public section

/- Finite sets are interpreted on labels 0 through 15. The definitions of
cells and fam agree with the column reader and the common pricing setup. -/
namespace Prefix16
open Heavy16 Finset Cov
set_option autoImplicit false
set_option maxHeartbeats 900000

def cells (a : Nat) : Mask := (range 16).filter (fun i => a.testBit i)
def fam (A : List Nat) : Family := (A.map cells).toFinset

theorem mem_cells {a i : Nat} : i ∈ cells a ↔ i < 16 ∧ a.testBit i = true := by
  simp [cells]

theorem member {A : List Nat} {S : Mask} : S ∈ fam A ↔ ∃ a ∈ A, cells a = S := by
  simp only [fam,List.mem_toFinset,List.mem_map]

theorem represent (S : Mask) (small : S ⊆ range 16) : ∃ a < 2^16, cells a = S := by
  let bits := fun i : Nat => decide (i ∈ S)
  refine ⟨Transport.encode bits 16,Transport.below _,?_⟩
  ext i
  rw [mem_cells,Transport.encode_spec]
  simp only [bits,decide_eq_true_eq]
  exact ⟨fun h => h.2.2,fun h => ⟨mem_range.mp (small h),mem_range.mp (small h),h⟩⟩

theorem low_injective {a b : Nat} (ha : a < 2^16) (hb : b < 2^16)
    (e : cells a = cells b) : a = b := by
  refine Transport.low_ext ha hb fun i hi => Bool.eq_iff_iff.mpr ?_
  have same : i ∈ cells a ↔ i ∈ cells b := by rw [e]
  simpa only [mem_cells,hi,true_and] using same

theorem distinct {A : List Nat} (h : Rows A) : (A.map cells).Nodup :=
  h.1.map_on fun a ha b hb => low_injective (h.2 a ha) (h.2 b hb)

theorem size {A : List Nat} (h : Rows A) : (fam A).card = A.length := by
  rw [fam,List.toFinset_card_of_nodup (distinct h),List.length_map]

private theorem filter_count (p : Nat → Bool) :
    ((List.range 16).filter p).length = ((range 16).filter fun i => p i).card := by
  have e : ((List.range 16).filter p).toFinset = (range 16).filter fun i => p i := by
    ext i
    simp
  rw [← e,List.toFinset_card_of_nodup (List.nodup_range.filter p)]

theorem count_cells (a : Nat) : Cov.count 16 a = (cells a).card :=
  filter_count a.testBit

theorem coefficient (a b : Nat) :
    coeff a b = (cells a ∩ cells b).card - 1 := by
  rw [coeff,filter_count]
  have e : ((range 16).filter (fun i => a.testBit i && b.testBit i)) = cells a ∩ cells b := by
    ext i
    simp only [mem_filter,mem_range,Bool.and_eq_true,mem_inter,mem_cells]
    exact ⟨fun ⟨h,x,y⟩ => ⟨⟨h,x⟩,h,y⟩,fun ⟨⟨h,x⟩,_,y⟩ => ⟨h,x,y⟩⟩
  rw [e]

theorem real_entry (a b : Nat) (meet : (cells a ∩ cells b).Nonempty) :
    (coeff a b : ℝ) = contact (cells a) (cells b) := by
  have one : 1 ≤ (cells a ∩ cells b).card := card_pos.mpr meet
  rw [coefficient,Nat.cast_sub one,Nat.cast_one,contact]

end Prefix16
