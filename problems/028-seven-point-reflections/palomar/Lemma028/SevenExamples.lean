module

public import Lemma028.SevenBase

@[expose] public section

namespace Seven
open Finset Reflection019
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def Best (A : Finset ℤ) (k : ℕ) : Prop :=
  (∀ z ∈ A, k ≤ score (A.erase z)) ∧ ∃ z ∈ A, score (A.erase z) = k

def Profile (xs : List ℤ) (s : ℕ) (ds : List ℕ) (k : ℕ) : Prop :=
  let A := xs.toFinset
  A.card=7 ∧ ProgressionFree A ∧ score A=s ∧ xs.map (fun z => score (A.erase z))=ds ∧ Best A k

theorem exampleP : Profile [0,1,3,4,9,10,12] 33 [28,27,28,29,27,28,27] 27 := by
  unfold Profile ProgressionFree Best
  decide +kernel

theorem exampleQ : Profile [0,1,3,7,9,10,12] 33 [27,28,28,29,29,26,27] 26 := by
  unfold Profile ProgressionFree Best
  decide +kernel

theorem example35 : Profile [0,2,3,5,11,12,16] 35 [29,30,29,30,30,31,28] 28 := by
  unfold Profile ProgressionFree Best
  decide +kernel

theorem example36 : Profile [0,1,3,4,10,11,13] 36 [29,30,30,32,29,29,29] 29 := by
  unfold Profile ProgressionFree Best
  decide +kernel

/-- Reversed orientation and a non-unit step, in increasing order. -/
theorem backwards : Profile [-31,-25,-22,-7,-4,2,5] 33 [27,28,27,29,28,27,28] 27 ∧
    ([-31,-25,-22,-7,-4,2,5] : List ℤ).toFinset = P.image (affine 5 (-3)) := by
  unfold Profile ProgressionFree Best
  decide +kernel

theorem best_image {A B : Finset ℤ} {k : ℕ} (h : HasAffineShape A B) (b : Best B k) :
    Best A k := by
  obtain ⟨t,d,hd,rfl⟩ := h
  constructor
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [score_erase _ _ hd]
    exact b.1 j hj
  · obtain ⟨i,hi,eq⟩ := b.2
    exact ⟨_,mem_image_of_mem _ hi,(score_erase _ _ hd i).trans eq⟩

theorem P_value : score P = 33 ∧ Best P 27 := ⟨exampleP.2.2.1,exampleP.2.2.2.2⟩
theorem Q_value : score Q = 33 ∧ Best Q 26 := ⟨exampleQ.2.2.1,exampleQ.2.2.2.2⟩

end Seven
