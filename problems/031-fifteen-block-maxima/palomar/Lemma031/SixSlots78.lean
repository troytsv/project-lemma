module

public import Lemma031.Remainder78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

def countAt (A : Family) (p : Edge) := ∑ q ∈ A, extra q p

theorem count_eq {A : Family} (a : A ⊆ z.F) {p : Edge} (hp : p ∈ A) :
    (∑ x ∈ p, deg A x) = countAt A p + A.card + 3 := by
  have e (q : Edge) (hq : q ∈ A) :
      (q ∩ p).card = extra q p + 1 + if p = q then 3 else 0 := by
    by_cases eq : p = q
    · subst q
      rw [inter_self,z.size_F (a hp)]
      simp [extra]
    have n := card_pos.mpr (z.four_hits q (a hq) p (a hp))
    rw [extra,ite_eq_right (Ne.symm eq),ite_eq_right eq];omega
  rw [inc,sum_congr rfl e,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    sum_ite_eq,ite_eq_left hp];rfl

theorem counts_six {x : Site} (six : deg z.F x = 6) (void : load z.G z.w x = 0) :
    let A := star z.F x
    (∀ p ∈ A, countAt A p ≤ 3) ∧ (∑ p ∈ A, countAt A p) = 8 ∧
      (∑ p ∈ A, (3-(countAt A p:ℝ))*(17-z.w p)) ≤ 8 := by
  let A := star z.F x
  have sub : A ⊆ z.F := filter_subset _ _
  have card : A.card = 6 := six
  obtain ⟨_,_,two,lost4⟩ := z.clear_six x six void
  have top (p : Edge) (hp : p ∈ A) : countAt A p ≤ 3 := by
    have xp := (mem_filter.mp hp).2
    have e := z.count_eq sub hp
    have b := sum_le_sum (s := p.erase x) fun y hy =>
      two y (mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_univ _⟩)
    change (∑ y ∈ p.erase x, deg A y) ≤ ∑ _ ∈ p.erase x, 2 at b
    rw [sum_const,smul_eq_mul,card_erase_of_mem xp,z.size_F (sub hp)] at b
    have center : deg A x = 6 := by
      have h : star A x = A := filter_true_of_mem fun p hp => (mem_filter.mp hp).2
      rw [deg,h,card]
    rw [← add_sum_erase _ _ xp,center] at e
    omega
  have twice := sum_congr (s₁ := univ.erase x) rfl fun y hy =>
    show deg A y * deg A y = deg A y + 2*(freq z.F x y-1) by
      have hy' := two y hy
      change freq z.F x y * freq z.F x y = freq z.F x y + 2*(freq z.F x y-1)
      generalize e : freq z.F x y = i at *
      interval_cases i <;> decide
  rw [sum_add_distrib,← mul_sum] at twice
  change (∑ y ∈ univ.erase x, deg A y*deg A y) =
    (∑ y ∈ univ.erase x, freq z.F x y)+2*lost z.F x at twice
  rw [z.slots,six,lost4] at twice
  have tot := ordered_eq A (fun _ h => z.size_F (sub h))
    (fun p hp q hq => z.four_hits p (sub hp) q (sub hq))
  have center : deg A x = 6 := by
    have h : star A x = A := filter_true_of_mem fun p hp => (mem_filter.mp hp).2
    rw [deg,h,card]
  rw [← add_sum_erase _ _ (mem_univ x),center,twice,card] at tot
  have eq : (∑ p ∈ A, countAt A p) = 8 := by
    unfold countAt
    rw [sum_comm]; exact (show ordered A = 8 by omega)
  refine ⟨top,eq,?_⟩
  have price : (∑ p ∈ A, (countAt A p:ℝ)*z.w p) = z.repeatCost A := by
    simp only [countAt,Nat.cast_sum,sum_mul,repeatCost]
    rw [sum_comm]
  have f (p : Edge) : (3-(countAt A p:ℝ))*(17-z.w p) =
      3*(17-z.w p) - 17*(countAt A p:ℝ) + (countAt A p:ℝ)*z.w p := by ring
  have b := z.high_load x
  have r := z.pay_slack x
  norm_num [six,void] at b r
  change (∑ p ∈ A, (3-(countAt A p:ℝ))*(17-z.w p)) ≤ 8
  rw [sum_congr rfl (fun p _ => f p),sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    ← Nat.cast_sum,eq,price]
  change 3*z.D A-17*((8:ℕ):ℝ)+z.repeatCost A ≤ 8
  unfold A
  norm_num
  linarith [z.high_nonneg (star z.F x)]

private theorem pigeon {A : Family} {P : Edge}
    (touch : ∀ p ∈ A, (p ∩ P).Nonempty) (sm : P.card < A.card) :
    ∃ y ∈ P, ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ y ∈ p ∧ y ∈ q := by
  have low := sum_le_sum (s := A) fun p hp => show 1 ≤ (p ∩ P).card from card_pos.mpr (touch p hp)
  rw [← inc,sum_const,smul_eq_mul,mul_one] at low
  have ex : ∃ y ∈ P, 1 < deg A y := by
    by_contra! bad
    have b := sum_le_sum bad
    rw [sum_const,smul_eq_mul,mul_one] at b
    omega
  obtain ⟨y,hy,hi⟩ := ex
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp hi
  exact ⟨y,hy,p,(mem_filter.mp hp).1,q,(mem_filter.mp hq).1,ne,
    (mem_filter.mp hp).2,(mem_filter.mp hq).2⟩

theorem double_pairs {x : Site} (six : deg z.F x = 6) (void : load z.G z.w x = 0) :
    let A := star z.F x
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ 1 ≤ extra p q ∧
      ∃ u ∈ (A.erase p).erase q, ∃ v ∈ (A.erase p).erase q, u ≠ v ∧ 1 ≤ extra u v := by
  let A := star z.F x
  have sub : A ⊆ z.F := filter_subset _ _
  have card : A.card = 6 := six
  have ex : ∃ P ∈ z.F, P ∉ A := by
    by_contra! bad
    have u := card_le_card (show z.F ⊆ A from fun p hp => bad p hp)
    have t : 9 ≤ z.F.card := z.count
    omega
  obtain ⟨P,hP,off⟩ := ex
  have out : x ∉ P := fun m => off (mem_filter.mpr ⟨hP,m⟩)
  obtain ⟨y,hy,p,hp,q,hq,ne,yp,yq⟩ := pigeon (A := A) (P := P)
    (fun i hi => z.four_hits i (sub hi) P hP) (by rw [z.size_F hP,card];decide)
  have pair (i j : Edge) (iA : i ∈ A) (jA : j ∈ A) (ij : i ≠ j)
      (w : Site) (hw : w ∈ P) (wi : w ∈ i) (wj : w ∈ j) : 1 ≤ extra i j := by
    have c : ({x,w} : Edge) ⊆ i ∩ j := insert_subset
      (mem_inter.mpr ⟨(mem_filter.mp iA).2,(mem_filter.mp jA).2⟩) (singleton_subset_iff.mpr
      (mem_inter.mpr ⟨wi,wj⟩))
    have h := card_le_card c
    rw [card_pair (show x ≠ w by rintro rfl;exact out hw)] at h
    rw [extra,ite_eq_right ij];omega
  refine ⟨p,hp,q,hq,ne,pair p q hp hq ne y hy yp yq,?_⟩
  let B := (A.erase p).erase q
  have ba : B ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have few : deg A y ≤ 2 := (z.clear_six x six void).2.2.1 y
    (mem_erase.mpr ⟨by rintro rfl;exact out hy,mem_univ _⟩)
  have no (i : Edge) (hi : i ∈ B) : y ∉ i := by
    intro yi
    have tr : ({i,p,q} : Family) ⊆ star A y := by
      simp [insert_subset_iff,star,ba hi,hp,hq,yi,yp,yq]
    have h := card_le_card tr
    rw [card_insert_of_notMem (by simp [(mem_erase.mp hi).1,(mem_erase.mp (mem_erase.mp hi).2).1]),
      card_pair ne] at h
    unfold deg at few
    omega
  have hits (i : Edge) (hi : i ∈ B) : (i ∩ P.erase y).Nonempty := by
    obtain ⟨j,hj⟩ := z.four_hits i (sub (ba hi)) P hP
    obtain ⟨ji,jP⟩ := mem_inter.mp hj
    exact ⟨j,mem_inter.mpr ⟨ji,mem_erase.mpr ⟨by rintro rfl;exact no i hi ji,jP⟩⟩⟩
  have size : (P.erase y).card < B.card := by
    unfold B
    rw [card_erase_of_mem hy,z.size_F hP,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hq⟩),
      card_erase_of_mem hp,card]
    decide
  obtain ⟨w,hw,u,hu,v,hv,dif,wu,wv⟩ := pigeon hits size
  exact ⟨u,hu,v,hv,dif,pair u v (ba hu) (ba hv) dif w (mem_erase.mp hw).2 wu wv⟩

end Stars15.Frame78
