module

public import Lemma038.FourFibresQuot
public import Lemma038.FourFibresNine

@[expose] public section

/-! Centers are genuine group elements, with one in each occupied
    coset. Changing them within their cosets does not change the
    progression test. -/
namespace AbelianFour
open AbelianTriple Finset Fibre
variable {G : Type*} [AddCommGroup G] {a b : G} {S Z : Finset G}

def CentersDistinct (Z : Finset G) (a b : G) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, InH a b (x-y) → x = y

lemma CentersDistinct.same (hd : CentersDistinct Z a b) (pl : Plane a b)
    {z w x : G} (hz : z ∈ Z) (hw : w ∈ Z) (hu : InH a b (x-z)) (hv : InH a b (x-w)) :
    z = w := by
  apply hd z hz w hw
  rw [show z-w = (x-w)-(x-z) by abel]
  exact hsub pl hv hu

namespace Fibre

def CenterAt (S : Finset G) (a b z : G) : Prop :=
  ∀ y : G, InH a b (y-z) → (y ∈ S ↔ Arm a b (y-z))

/-- Two centers in the same coset would produce opposite translates
    of a single arm. Its progression forces the centers to agree. -/
lemma CenterAt.unique (pl : Plane a b) {z w : G} (h : CenterAt S a b z)
    (k : CenterAt S a b w) (d : InH a b (z-w)) : z = w := by
  have ha : Arm a b a := Or.inl rfl
  have hg {c r : G} (f : CenterAt S a b c) (g : CenterAt S a b r)
      (e : InH a b (c-r)) : Arm a b (c+a-r) := by
    have l : InH a b (c+a-r) := by
      rw [show c+a-r = (c-r)+a by abel]
      exact hadd pl e (arm_mem ha)
    exact (g _ l).mp (shift_arm f ha)
  have u := hg h k d
  have v := hg k h (by rw [← neg_sub]; exact hneg d)
  have same := (arm_free pl u ha v (by abel)).1
  have hh : z+a = w+a := by
    rw [← sub_add_cancel (z+a) w,same,add_comm]
  exact add_right_cancel hh

end Fibre

variable [DecidableEq G]

def crossesAt (Z : Finset G) (a b : G) : Finset G :=
  Z.biUnion fun z => cross z a b

lemma mem_crossesAt {x : G} :
    x ∈ crossesAt Z a b ↔ ∃ z ∈ Z, Arm a b (x-z) := by
  simp only [crossesAt,mem_biUnion,mem_cross]

theorem representatives (pl : Plane a b) (cr : Crosses S a b) :
    ∃ Z : Finset G, CentersDistinct Z a b ∧ crossesAt Z a b = S := by
  classical
  let R := (S.image (fun x => x-a)).filter (CenterAt S a b)
  have good {z : G} (hz : z ∈ R) : CenterAt S a b z := (mem_filter.mp hz).2
  refine ⟨R,?_,?_⟩
  · intro z hz w hw e
    exact CenterAt.unique pl (good hz) (good hw) e
  · ext x
    rw [mem_crossesAt]
    constructor
    · rintro ⟨z,hz,u⟩
      exact (good hz x (arm_mem u)).mpr u
    · intro hx
      obtain ⟨z,hz,h⟩ := cr x hx
      have ha : Arm a b a := Or.inl rfl
      exact ⟨z,mem_filter.mpr ⟨mem_image.mpr ⟨z+a,shift_arm h ha,by abel⟩,h⟩,hz⟩

theorem all_centers (Z : Finset G) (pl : Plane a b) (hd : CentersDistinct Z a b) :
    Crosses (crossesAt Z a b) a b := by
  intro x hx
  obtain ⟨z,hz,u⟩ := mem_crossesAt.mp hx
  refine ⟨z,u,?_⟩
  intro y hy
  rw [mem_crossesAt]
  constructor
  · rintro ⟨w,hw,v⟩
    rw [hd.same pl hz hw hy (arm_mem v)]
    exact v
  · exact fun v => ⟨z,hz,v⟩

theorem centers_quotient (Z : Finset G) (pl : Plane a b) :
    QuotFree (crossesAt Z a b) a b ↔ QuotFree Z a b := by
  constructor
  · intro q
    apply quotient_cover pl q
    intro z hz
    have hm : z+a ∈ crossesAt Z a b :=
      mem_crossesAt.mpr ⟨z,hz,Or.inl (by abel)⟩
    exact ⟨z+a,hm,by rw [show z-(z+a) = -a by abel]; exact arm_mem (Or.inr (Or.inl rfl))⟩
  · intro q
    apply quotient_cover pl q
    intro x hx
    obtain ⟨z,hz,u⟩ := mem_crossesAt.mp hx
    exact ⟨z,hz,arm_mem u⟩

theorem arbitrary_centers (Z : Finset G) {a b : G} (pl : Plane a b)
    (hd : CentersDistinct Z a b) (qf : QuotFree Z a b) :
    Crosses (crossesAt Z a b) a b ∧ QuotFree (crossesAt Z a b) a b :=
  ⟨all_centers Z pl hd,(centers_quotient Z pl).mpr qf⟩

theorem crosses_card (Z : Finset G) {a b : G} (pl : Plane a b) (hd : CentersDistinct Z a b) :
    (crossesAt Z a b).card = 4*Z.card := by
  have disj : (↑Z : Set G).PairwiseDisjoint (fun z => cross z a b) := by
    intro z hz w hw ne
    exact disjoint_left.mpr fun _ u v =>
      ne (hd.same pl hz hw (arm_mem (mem_cross.mp u)) (arm_mem (mem_cross.mp v)))
  rw [crossesAt,card_biUnion disj]
  simp only [fun z => cross_card z pl,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

end AbelianFour
