module

public import Lemma038.FourFibresPlane

@[expose] public section

/-! The nine offsets are addressed by unique signed axis coordinates. -/
namespace AbelianFour.Fibre
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] {a b u v : G}

lemma neg_distinct (h : a ≠ 0) (e : a+a+a = 0) : a ≠ -a := by
  intro same
  have h2 : a+a = 0 := add_eq_zero_iff_eq_neg.mpr same
  rw [h2,zero_add] at e
  exact h e

lemma independent (pl : Plane a b) (ha : Axis a u) (hb : Axis b u) : u = 0 := by
  rcases ha with h|rfl|rfl
  · exact h
  · rcases hb with h|h|h
    · exact h
    · exact (pl.ab h).elim
    · exact (pl.anb h).elim
  · rcases hb with h|h|h
    · exact h
    · exact (pl.anb (neg_eq_iff_eq_neg.mp h)).elim
    · exact (pl.ab (neg_injective h)).elim

variable [DecidableEq G]

def line (a : G) : Finset G := {0,a,-a}

lemma mem_line : u ∈ line a ↔ Axis a u := by
  simp only [line,mem_insert,mem_singleton,Axis]

lemma line_card (h : a ≠ 0) (e : a+a+a = 0) : (line a).card = 3 :=
  card_eq_three.mpr ⟨0,a,-a,Ne.symm h,Ne.symm (neg_ne_zero.mpr h),neg_distinct h e,rfl⟩

lemma unique_pair (pl : Plane a b) :
    Set.InjOn label (↑(line a ×ˢ line b) : Set (G × G)) := by
  rintro ⟨x,y⟩ h ⟨r,s⟩ h' e
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨hr,hs⟩ := mem_product.mp h'
  change x+y = r+s at e
  have eq : x-r = s-y := by
    rw [show x-r = x+y-r-y by abel,e]
    abel
  have zero : x-r = 0 := by
    apply independent pl
    · rw [sub_eq_add_neg]
      exact axis_add pl.a3 (mem_line.mp hx) (axis_neg (mem_line.mp hr))
    · rw [eq,sub_eq_add_neg]
      exact axis_add pl.b3 (mem_line.mp hs) (axis_neg (mem_line.mp hy))
  exact Prod.ext (sub_eq_zero.mp zero) (sub_eq_zero.mp (eq.symm.trans zero)).symm

def nine (a b : G) : Finset G := sums (line a) (line b)

lemma mem_nine : v ∈ nine a b ↔ InH a b v := by
  rw [nine,mem_sums]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact join_axes (mem_line.mp hx) (mem_line.mp hy)
  · intro h
    obtain ⟨x,y,hx,hy,e⟩ := axes h
    exact ⟨x,mem_line.mpr hx,y,mem_line.mpr hy,e⟩

lemma nine_card (pl : Plane a b) : (nine a b).card = 9 := by
  rw [nine,sums,card_image_iff.mpr (unique_pair pl),card_product,
    line_card pl.a0 pl.a3,line_card pl.b0 pl.b3]

def cross (z a b : G) : Finset G := {z+a,z-a,z+b,z-b}

lemma mem_cross {z x : G} : x ∈ cross z a b ↔ Arm a b (x-z) := by
  simp only [cross,mem_insert,mem_singleton,Arm,sub_eq_iff_eq_add]
  rw [add_comm a z,add_comm (-a) z,add_comm b z,add_comm (-b) z]
  simp only [sub_eq_add_neg]

lemma cross_card (z : G) (pl : Plane a b) : (cross z a b).card = 4 := by
  simp only [cross,sub_eq_add_neg]
  refine card_eq_four.mpr ⟨_,_,_,_,?_,?_,?_,?_,?_,?_,rfl⟩
  · exact fun h => neg_distinct pl.a0 pl.a3 (add_left_cancel h)
  · exact fun h => pl.ab (add_left_cancel h)
  · exact fun h => pl.anb (add_left_cancel h)
  · exact fun h => pl.anb (neg_eq_iff_eq_neg.mp (add_left_cancel h))
  · exact fun h => pl.ab (neg_injective (add_left_cancel h))
  · exact fun h => neg_distinct pl.b0 pl.b3 (add_left_cancel h)

lemma square_card (t : G) (pl : Plane a b) : (square t a b).card = 4 := by
  have k {u : G} (h : u ≠ 0) : t ≠ t+u := fun f => h (add_left_cancel
    (show t+u=t+0 by rw [f.symm,add_zero]))
  have n : a+b ≠ 0 := fun h => pl.anb (eq_neg_of_add_eq_zero_left h)
  refine card_eq_four.mpr ⟨t,t+a,t+b,t+a+b,k pl.a0,k pl.b0,?_,?_,?_,?_,rfl⟩
  · rw [add_assoc]; exact k n
  · exact fun f => pl.ab (add_left_cancel f)
  · exact fun f => k pl.b0 (by
      have h := add_left_cancel (show t+a+0 = t+a+b by rw [add_zero]; exact f)
      rw [← h,add_zero])
  · exact fun f => k pl.a0 (add_right_cancel f)

end AbelianFour.Fibre
