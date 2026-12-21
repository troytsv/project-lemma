import Seven

/-! The two consecutive deletions at the wider end use only the two minimum models. -/
namespace Seven
open Reflection019 Finset
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def Biggest (A : Finset ℤ) (x y : ℤ) :=
  (∀ z ∈ A, z ≤ x) ∧ (∀ z ∈ A.erase x, z ≤ y)
def Smallest (A : Finset ℤ) (x y : ℤ) :=
  (∀ z ∈ A, x ≤ z) ∧ (∀ z ∈ A.erase x, y ≤ z)

def FromWide (A : Finset ℤ) :=
  ∃ x ∈ A, ∃ y ∈ A.erase x, ∃ l ∈ A, ∃ r ∈ A.erase l,
    ((Biggest A x y ∧ Smallest A l r) ∨ (Smallest A x y ∧ Biggest A l r)) ∧
    x-y=2*(r-l) ∧ score (A.erase x)=27 ∧ score ((A.erase x).erase y) ≤ 20

private def Model (B : Finset ℤ) :=
  12 ∈ B ∧ 10 ∈ B.erase 12 ∧ 0 ∈ B ∧ 1 ∈ B.erase 0 ∧
    Biggest B 12 10 ∧ Smallest B 0 1 ∧
    score (B.erase 12)=27 ∧ score ((B.erase 12).erase 10) ≤ 20

private theorem both_models : Model P ∧ Model Q := by
  unfold Model Biggest Smallest
  decide +kernel

private theorem wide_image {B : Finset ℤ} (h : Model B) (t : ℤ) {d : ℤ} (nz : d ≠ 0) :
    FromWide (B.image (affine t d)) := by
  obtain ⟨hw,hv,hl,hr,⟨ma,ma'⟩,⟨mi,mi'⟩,s,e⟩ := h
  have inj := affine_injective t nz
  refine ⟨affine t d 12,mem_image_of_mem _ hw,
    affine t d 10,?_,affine t d 0,mem_image_of_mem _ hl,affine t d 1,?_,?_,?_,?_,?_⟩
  · rw [← image_erase inj]
    exact mem_image_of_mem _ hv
  · rw [← image_erase inj]
    exact mem_image_of_mem _ hr
  · unfold Biggest Smallest
    simp only [← image_erase inj,forall_mem_image]
    rcases lt_or_gt_of_ne nz with neg|pos
    · have down {a b : ℤ} (le : a ≤ b) : affine t d b ≤ affine t d a :=
        add_le_add_right (mul_le_mul_of_nonpos_left le neg.le) t
      exact Or.inr ⟨⟨fun z hz => down (ma z hz), fun z hz => down (ma' z hz)⟩,
        ⟨fun z hz => down (mi z hz), fun z hz => down (mi' z hz)⟩⟩
    · have up {a b : ℤ} (le : a ≤ b) : affine t d a ≤ affine t d b :=
        add_le_add_right (mul_le_mul_of_nonneg_left le pos.le) t
      exact Or.inl ⟨⟨fun z hz => up (ma z hz), fun z hz => up (ma' z hz)⟩,
        ⟨fun z hz => up (mi z hz), fun z hz => up (mi' z hz)⟩⟩
  · unfold affine
    ring
  · rw [score_erase _ t nz,s]
  · rw [← image_erase inj,score_erase _ t nz]
    exact e

theorem wider_end (A : Finset ℤ) (n : A.card=7) (ap : ProgressionFree A)
    (h : score A ≤ 33) : FromWide A := by
  rcases inverse n ap h with ⟨⟨t,d,ne,rfl⟩,_⟩|⟨⟨t,d,ne,rfl⟩,_⟩
  · exact wide_image both_models.1 t ne
  · exact wide_image both_models.2 t ne

/-- Every pair is tested, including nonadjacent pairs. -/
theorem pair_floor : ∀ i ∈ P, ∀ j ∈ P.erase i, 20 ≤ score ((P.erase i).erase j) := by
  decide +kernel

theorem two_sharp (b c : ℕ) :
    (∀ A : Finset ℤ, A.card=7 → ProgressionFree A → score A ≤ 33 →
      ∃ i ∈ A, ∃ j ∈ A.erase i, score (A.erase i) ≤ b ∧ score ((A.erase i).erase j) ≤ c)
      ↔ 27 ≤ b ∧ 20 ≤ c := by
  constructor
  · intro all
    obtain ⟨i,hi,j,hj,x,y⟩ := all P exampleP.1 exampleP.2.1 P_value.1.le
    exact ⟨(P_value.2.1 i hi).trans x,(pair_floor i hi j hj).trans y⟩
  · rintro ⟨lo,hi⟩ A n ap h
    obtain ⟨x,hx,y,hy,_,_,_,_,_,_,score1,score2⟩ := wider_end A n ap h
    exact ⟨x,hx,y,hy,score1.le.trans lo,score2.trans hi⟩

theorem opposite_end :
    score (P.erase 0) = 28 ∧ score ((P.erase 0).erase 1) = 21 ∧
    score ((P.erase 12).erase 10) = 20 ∧ score ((Q.erase 12).erase 10) = 19 := by
  decide +kernel

end Seven
