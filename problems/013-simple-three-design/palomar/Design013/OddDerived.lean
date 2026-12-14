module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

@[expose] public section

namespace Design16.OddDerived

open Finset
variable {α : Type} [DecidableEq α]

def count (F : Finset (Finset α)) (S : Finset α) : ℕ :=
  (F.filter (fun B => S ⊆ B)).card

theorem moments (F : Finset (Finset α)) (U : Finset α) (n : ℕ) :
    ∑ S ∈ U.powersetCard n, count F S = ∑ B ∈ F, (U ∩ B).card.choose n := by
  calc
    _ = ∑ S ∈ U.powersetCard n, ∑ B ∈ F, (if S ⊆ B then 1 else 0 : ℕ) := by
      simp [count]
    _ = ∑ B ∈ F, ∑ S ∈ U.powersetCard n, (if S ⊆ B then 1 else 0 : ℕ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro B _
      have e : ((U.powersetCard n).filter fun S => S ⊆ B) = (U ∩ B).powersetCard n := by
        ext S
        simp only [mem_filter, mem_powersetCard, subset_inter_iff]
        tauto
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, e, card_powersetCard]

theorem extending (F : Finset (Finset α)) {U S : Finset α} {k n : ℕ}
    (hk : ∀ B ∈ F, B ⊆ U ∧ B.card = k) :
    ∑ T ∈ (U \ S).powersetCard n, count F (S ∪ T) =
      count F S * (k - S.card).choose n := by
  have hcount (T : Finset α) : count (F.filter fun B => S ⊆ B) T = count F (S ∪ T) := by
    unfold count
    rw [filter_filter]
    simp [union_subset_iff]
  simp_rw [← hcount]
  rw [moments]
  calc
    _ = ∑ _B ∈ F.filter (fun B => S ⊆ B), (k - S.card).choose n := by
      apply sum_congr rfl
      intro B hB
      obtain ⟨hb,hs⟩ := mem_filter.mp hB
      obtain ⟨hsub,hcard⟩ := hk B hb
      have he : (U \ S) ∩ B = B \ S := by
        ext x
        simp only [mem_inter, mem_sdiff]
        constructor
        · tauto
        · exact fun ⟨hx,hn⟩ => ⟨⟨hsub hx,hn⟩,hx⟩
      rw [he, card_sdiff_of_subset hs, hcard]
    _ = _ := by simp [count]

theorem two_parameters {F : Finset (Finset α)} {U : Finset α}
    (hu : U.card = 15) (hk : ∀ B ∈ F, B ⊆ U ∧ B.card = 6)
    (hpair : ∀ T ⊆ U, T.card = 2 → count F T = 5) :
    F.card = 35 ∧ ∀ x ∈ U, count F {x} = 14 := by
  constructor
  · have h := extending F (U := U) (S := ∅) (n := 2) hk
    have left : ∑ T ∈ (U \ ∅).powersetCard 2, count F (∅ ∪ T) = 525 := by
      calc
        _ = ∑ _T ∈ U.powersetCard 2, 5 := by
          simp only [sdiff_empty, empty_union]
          exact sum_congr rfl fun T ht => hpair T (mem_powersetCard.mp ht).1 (mem_powersetCard.mp ht).2
        _ = _ := by norm_num [card_powersetCard,hu]; decide
    rw [left] at h
    norm_num [count] at h
    change 525 = F.card * 15 at h
    omega
  · intro x hx
    have h := extending F (U := U) (S := {x}) (n := 1) hk
    have left : ∑ T ∈ (U \ {x}).powersetCard 1, count F ({x} ∪ T) = 70 := by
      calc
        _ = ∑ _T ∈ (U \ {x}).powersetCard 1, 5 := by
          apply sum_congr rfl
          intro T ht
          obtain ⟨hs,hsz⟩ := mem_powersetCard.mp ht
          have hnx : x ∉ T := fun hm => (mem_sdiff.mp (hs hm)).2 (mem_singleton_self x)
          exact hpair _ (union_subset (singleton_subset_iff.mpr hx) (hs.trans sdiff_subset))
            (by rw [singleton_union, card_insert_of_notMem hnx, hsz])
        _ = _ := by norm_num [card_powersetCard,card_sdiff_of_subset (singleton_subset_iff.mpr hx),hu]
    rw [left] at h
    have hh : 70 = count F {x} * 5 := by simpa using h
    omega

theorem two_intersection_partners {F : Finset (Finset α)} {U A : Finset α}
    (hA : A ∈ F) (hu : U.card = 15) (hk : ∀ B ∈ F, B ⊆ U ∧ B.card = 6)
    (hpair : ∀ T ⊆ U, T.card = 2 → count F T = 5) :
    12 ≤ (F.filter (fun B => (A ∩ B).card = 2)).card := by
  obtain ⟨hF,hd⟩ := two_parameters hu hk hpair
  obtain ⟨has,hac⟩ := hk A hA
  have h1 : ∑ B ∈ F, (A ∩ B).card = 84 := by
    have hchoose : (∑ B ∈ F, (A ∩ B).card) = ∑ B ∈ F, (A ∩ B).card.choose 1 :=
      sum_congr rfl (fun _ _ => (Nat.choose_one_right _).symm)
    rw [hchoose, ← moments]
    calc
      _ = ∑ _S ∈ A.powersetCard 1, 14 := by
        apply sum_congr rfl
        intro S hS
        obtain ⟨hSA,hS1⟩ := mem_powersetCard.mp hS
        obtain ⟨x,rfl⟩ := card_eq_one.mp hS1
        exact hd x (has (singleton_subset_iff.mp hSA))
      _ = _ := by norm_num [card_powersetCard,hac]
  have h2 : ∑ B ∈ F, (A ∩ B).card.choose 2 = 75 := by
    rw [← moments]
    calc
      _ = ∑ _S ∈ A.powersetCard 2, 5 := by
        apply sum_congr rfl
        intro S hS
        obtain ⟨hSA,hS2⟩ := mem_powersetCard.mp hS
        exact hpair S (hSA.trans has) hS2
      _ = _ := by norm_num [card_powersetCard,hac]; decide
  have m1 : (∑ B ∈ F, ((A ∩ B).card : ℤ)) = 84 := by exact_mod_cast h1
  have m2 : (∑ B ∈ F, ((A ∩ B).card.choose 2 : ℤ)) = 75 := by exact_mod_cast h2
  have pointwise (B : Finset α) : (if B = A then 15 else 0 : ℤ) ≤
      2 * ((A ∩ B).card.choose 2 : ℤ) - 3 * (A ∩ B).card + 3 +
        (if (A ∩ B).card = 2 then 1 else 0 : ℤ) := by
    by_cases h : B = A
    · subst B
      norm_num [hac]
      decide
    · rw [ite_eq_right (fun hEq => False.elim (h hEq))]
      have hh : (A ∩ B).card ≤ 6 := (card_le_card inter_subset_left).trans_eq hac
      interval_cases (A ∩ B).card <;> decide
  have bound := sum_le_sum fun (B : Finset α) (_ : B ∈ F) => pointwise B
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,m1,m2] at bound
  simp [hA,hF] at bound
  omega

theorem even_link_excludes_two {F : Finset (Finset α)} {U A B : Finset α} {x : α}
    (hu : U.card = 15) (hk : ∀ C ∈ F, C ⊆ U ∧ C.card = 6)
    (hpair : ∀ T ⊆ U, T.card = 2 → count F T = 5)
    (heven : ∀ T ⊆ U, T.card = 3 → x ∈ T → count F T % 2 = 0)
    (hA : A ∈ F) (hB : B ∈ F) (hx : x ∈ A ∩ B) (hAB : (A ∩ B).card = 2) : False := by
  classical
  have hxu : x ∈ U := (hk A hA).1 (mem_inter.mp hx).1
  let X := U.erase x
  let G := F.filter (fun C => x ∈ C)
  let M : Matrix ↥X ↥G (ZMod 2) := fun y C => if y.val ∈ C.val then 1 else 0
  have hc (y z : α) : ((G.filter fun C => y ∈ C ∧ z ∈ C).card) = count F {x,y,z} := by
    unfold count
    congr 1
    ext C
    simp [G, and_assoc,insert_subset_iff]
  have gram : M * M.transpose = 1 := by
    ext y z
    rw [Matrix.mul_apply, Matrix.one_apply]
    calc
      _ = ∑ C : ↥G, (if y.val ∈ C.val ∧ z.val ∈ C.val then 1 else 0 : ZMod 2) := by
        apply sum_congr rfl
        intro C _
        change (if y.val ∈ C.val then (1 : ZMod 2) else 0) *
          (if z.val ∈ C.val then 1 else 0) = _
        by_cases hy : y.val ∈ C.val <;> by_cases hz : z.val ∈ C.val <;> simp [hy,hz]
      _ = (count F {x,y.val,z.val} : ZMod 2) := by
        rw [G.sum_coe_sort (fun C => if y.val ∈ C ∧ z.val ∈ C then (1 : ZMod 2) else 0),sum_boole,hc]
      _ = _ := by
        have hy := mem_erase.mp y.property
        have hz := mem_erase.mp z.property
        by_cases eq : y = z
        · obtain rfl := eq
          have h2 : ({x,y.val} : Finset α).card = 2 := card_pair hy.1.symm
          have hs : ({x,y.val} : Finset α) ⊆ U := by simp [insert_subset_iff,hxu,hy.2]
          simp [hpair _ hs h2]
          decide
        · have yz : y.val ≠ z.val := fun e => eq (Subtype.ext e)
          have h3 : ({x,y.val,z.val} : Finset α).card = 3 := by
            rw [card_insert_of_notMem (by simp [hy.1.symm,hz.1.symm]),card_pair yz]
          have hs : ({x,y.val,z.val} : Finset α) ⊆ U := by simp [insert_subset_iff,hxu,hy.2,hz.2]
          rw [ite_eq_right (fun bad => False.elim (eq bad)),ZMod.natCast_eq_zero_iff]
          exact Nat.dvd_of_mod_eq_zero (heven _ hs h3 (mem_insert_self _ _))
  have hX : Fintype.card ↥X = 14 := by rw [Fintype.card_coe,card_erase_of_mem hxu,hu]
  have hG : Fintype.card ↥G = 14 := by
    rw [Fintype.card_coe]
    simpa [G,count] using (two_parameters hu hk hpair).2 x hxu
  have gram' : M.transpose * M = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq ↥X ↥G (ZMod 2) (hX.trans hG.symm)).mp gram
  let a : ↥G := ⟨A,mem_filter.mpr ⟨hA,(mem_inter.mp hx).1⟩⟩
  let b : ↥G := ⟨B,mem_filter.mpr ⟨hB,(mem_inter.mp hx).2⟩⟩
  have ne : a ≠ b := by
    intro e
    have h : A = B := congrArg Subtype.val e
    subst B
    simp [(hk A hA).2] at hAB
  have hz := congrFun₂ gram' a b
  rw [Matrix.mul_apply,Matrix.one_apply_ne ne] at hz
  have hc' : X.filter (fun y => y ∈ A ∧ y ∈ B) = (A ∩ B).erase x := by
    ext y
    have h : y ∈ A → y ∈ U := fun hy => (hk A hA).1 hy
    simp only [X,mem_filter,mem_erase,mem_inter]
    tauto
  have sumEq : (∑ y : ↥X, M.transpose a y * M y b) = (1 : ZMod 2) := by
    calc
      _ = ∑ y : ↥X, (if y.val ∈ A ∧ y.val ∈ B then 1 else 0 : ZMod 2) := by
        apply sum_congr rfl
        intro y _
        change (if y.val ∈ A then (1 : ZMod 2) else 0) * (if y.val ∈ B then 1 else 0) = _
        by_cases ha : y.val ∈ A <;> by_cases hb : y.val ∈ B <;> simp [ha,hb]
      _ = _ := by
        rw [X.sum_coe_sort (fun y => if y ∈ A ∧ y ∈ B then (1 : ZMod 2) else 0),sum_boole,hc',
          card_erase_of_mem hx,hAB]
        decide
  rw [sumEq] at hz
  contradiction

theorem odd_triple {F : Finset (Finset α)} {U : Finset α}
    (hu : U.card = 15) (hk : ∀ B ∈ F, B ⊆ U ∧ B.card = 6)
    (hpair : ∀ T ⊆ U, T.card = 2 → count F T = 5) :
    ∃ T ⊆ U, T.card = 3 ∧ count F T % 2 = 1 := by
  by_contra h
  push Not at h
  have heven (T : Finset α) (hs : T ⊆ U) (h3 : T.card = 3) : count F T % 2 = 0 := by
    have hn := h T hs h3
    omega
  obtain ⟨hF,_⟩ := two_parameters hu hk hpair
  obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0 < F.card)
  have hp := two_intersection_partners hA hu hk hpair
  obtain ⟨B,hB'⟩ := card_pos.mp (by omega : 0 < (F.filter fun B => (A ∩ B).card = 2).card)
  obtain ⟨hB,hAB⟩ := mem_filter.mp hB'
  have hi : (A ∩ B).Nonempty := card_pos.mp (by omega : 0 < (A ∩ B).card)
  obtain ⟨x,hx⟩ := hi
  exact even_link_excludes_two hu hk hpair (fun T hs h3 _ => heven T hs h3) hA hB hx hAB

private theorem contraction_count (D : Finset (Finset α)) (p : α) (T : Finset α) (hp : p ∉ T) :
    count ((D.filter fun B => p ∈ B).image fun B => B.erase p) T = count D (insert p T) := by
  have sub (B : Finset α) : T ⊆ B.erase p ↔ T ⊆ B := by
    refine ⟨fun h => h.trans (erase_subset _ _), ?_⟩
    intro h x hx
    exact mem_erase.mpr ⟨fun e => hp (e ▸ hx), h hx⟩
  have eq : ((D.filter fun B => p ∈ B).image fun B => B.erase p).filter (fun B => T ⊆ B) =
      (D.filter fun B => insert p T ⊆ B).image (fun B => B.erase p) := by
    ext C
    constructor
    · intro h
      obtain ⟨hc,hs⟩ := mem_filter.mp h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hc
      obtain ⟨hBd,hBp⟩ := mem_filter.mp hB
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨hBd,insert_subset_iff.mpr ⟨hBp,(sub _).mp hs⟩⟩,rfl⟩
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      obtain ⟨hBd,hBs⟩ := mem_filter.mp hB
      obtain ⟨hBp,hBT⟩ := insert_subset_iff.mp hBs
      exact mem_filter.mpr ⟨mem_image.mpr ⟨B,mem_filter.mpr ⟨hBd,hBp⟩,rfl⟩,(sub _).mpr hBT⟩
  unfold count
  rw [eq]
  apply card_image_of_injOn
  intro A hA B hB h
  have hAp := (insert_subset_iff.mp (mem_filter.mp hA).2).1
  have hBp := (insert_subset_iff.mp (mem_filter.mp hB).2).1
  simpa [insert_erase hAp,insert_erase hBp] using congrArg (insert p) h

theorem physical_residual_even (D : Finset (Finset (Fin 16)))
    (hsize : ∀ B ∈ D, B.card = 7)
    (hindex : ∀ T : Finset (Fin 16), T.card = 3 → count D T = 5) (p : Fin 16) :
    ∃ T : Finset (Fin 16), p ∉ T ∧ T.card = 3 ∧
      count D (insert p T) % 2 = 1 ∧ count (D.filter fun B => p ∉ B) T % 2 = 0 := by
  let U := (univ : Finset (Fin 16)).erase p
  let E := (D.filter fun B => p ∈ B).image fun B => B.erase p
  have hU : U.card = 15 := by simp [U]
  have hE : ∀ B ∈ E, B ⊆ U ∧ B.card = 6 := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    obtain ⟨hAd,hAp⟩ := mem_filter.mp hA
    exact ⟨erase_subset_erase _ (subset_univ _),by rw [card_erase_of_mem hAp,hsize _ hAd]⟩
  have hsub (T : Finset (Fin 16)) (hT : T ⊆ U) : p ∉ T :=
    fun hp => notMem_erase _ _ (hT hp)
  have hpairs : ∀ T ⊆ U, T.card = 2 → count E T = 5 := by
    intro T hT h2
    rw [contraction_count _ _ _ (hsub T hT)]
    exact hindex _ (by rw [card_insert_of_notMem (hsub T hT),h2])
  obtain ⟨T,hT,h3,hodd⟩ := odd_triple hU hE hpairs
  have hp := hsub T hT
  rw [contraction_count _ _ _ hp] at hodd
  have hpSum : count D (insert p T) + count (D.filter fun B => p ∉ B) T = 5 := by
    rw [← hindex T h3]
    have hs := card_filter_add_card_filter_not (s := D.filter fun B => T ⊆ B) (fun B => p ∈ B)
    simpa [count,filter_filter,insert_subset_iff,and_comm] using hs
  exact ⟨T,hp,h3,hodd,by omega⟩

end Design16.OddDerived

#print axioms Design16.OddDerived.odd_triple
#print axioms Design16.OddDerived.physical_residual_even
