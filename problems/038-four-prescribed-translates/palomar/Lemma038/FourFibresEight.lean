module

public import Lemma038.FourFibresNine

@[expose] public section

/-! A cross plus a square misses exactly one of the nine offsets. -/
namespace AbelianFour.Fibre
open AbelianTriple Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {a b : G}

def eight (a b : G) : Finset G := {0,a,-a,b,-b,a+b,a-b,-a+b}

lemma fill : insert (-a-b) (eight a b) = nine a b := by
  ext x
  simp only [mem_nine,InH,Arm,eight,mem_insert,mem_singleton]
  tauto

lemma eight_card (pl : Plane a b) : (eight a b).card = 8 := by
  have low := card_insert_le (-a-b) (eight a b)
  rw [fill,nine_card pl] at low
  have high : (eight a b).card ≤ 8 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_six)))
  omega

lemma eight_mem {x : G} (h : x ∈ eight a b) : InH a b x := by
  rw [← mem_nine, ← fill]
  exact mem_insert_of_mem h

lemma local_sums (pl : Plane a b) : sums (cross 0 a b) (square 0 a b) = eight a b := by
  have aa : a+a = -a := eq_neg_of_add_eq_zero_left pl.a3
  have bb : b+b = -b := eq_neg_of_add_eq_zero_left pl.b3
  have ab : a+(a+b) = -a+b := by rw [← add_assoc,aa]
  have ba : b+(a+b) = a-b := by rw [add_left_comm,bb,sub_eq_add_neg]
  have ab' : -a+(a+b) = b := by abel
  have ba' : -b+(a+b) = a := by abel
  have m : -b+a = a-b := by abel
  ext x
  rw [mem_sums]
  simp only [cross,square,eight,mem_insert,mem_singleton,zero_sub,zero_add,
    or_and_right,exists_or,exists_eq_left]
  simp only [add_zero,aa,bb,neg_add_cancel,ab,ba,ab',ba',m,add_comm b a,eq_comm]
  tauto

lemma square_move {x t : G} :
    x ∈ square t a b ↔ x-t ∈ square 0 a b := by
  simp only [square,mem_insert,mem_singleton,zero_add,sub_eq_iff_eq_add]
  rw [add_comm a t,add_comm b t,add_comm (a+b) t,add_assoc]

lemma shifted (z t : G) (pl : Plane a b) :
    sums (cross z a b) (square t a b) = (eight a b).image ((z+t)+·) := by
  rw [← local_sums pl]
  ext w
  rw [mem_sums,mem_image]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    refine ⟨x-z+(y-t),mem_sums.mpr ⟨x-z,?_,y-t,square_move.mp hy,rfl⟩,by abel⟩
    rw [mem_cross,sub_zero]
    exact mem_cross.mp hx
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sums.mp hu
    refine ⟨x+z,?_,y+t,?_,by abel⟩
    · rw [mem_cross,add_sub_cancel_right]
      rwa [mem_cross,sub_zero] at hx
    · rwa [square_move,add_sub_cancel_right]

end AbelianFour.Fibre
