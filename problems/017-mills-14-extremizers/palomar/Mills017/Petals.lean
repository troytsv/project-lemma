module

public import Mills017.Eliminate
public import Mills017.Parts

@[expose] public section

open Finset L14

namespace Mills017

namespace EqualityData

private theorem bad_tip (z : EqualityData) (hD : z.D = 4) (hO : z.outside.card = 3)
    {b : Edge} (hb : b ∈ z.bad) :
    ∃ x, x ∉ z.outside ∧ b = insert x z.outside ∧ ∀ q ∈ z.G, x ∈ q := by
  have hbF := (z.mem_bad.mp hb).1
  have hb4 := (z.mem_F.mp hbF).2
  have hsub : z.outside ⊆ b := fun x hx => (z.outside_degree_bad hD hx).2 b hb
  have hcount := card_sdiff_add_card_eq_card hsub
  rw [hb4, hO] at hcount
  obtain ⟨x, hx⟩ := card_eq_one.mp (show (b \ z.outside).card = 1 by omega)
  have hxmem : x ∈ b \ z.outside := hx.symm ▸ mem_singleton_self x
  have hxo := (mem_sdiff.mp hxmem).2
  have hshape : b = insert x z.outside := by
    ext y
    constructor
    · intro hy
      by_cases hyo : y ∈ z.outside
      · exact mem_insert_of_mem hyo
      · have hy' : y ∈ b \ z.outside := mem_sdiff.mpr ⟨hy, hyo⟩
        rw [hx, mem_singleton] at hy'
        exact mem_insert.mpr (Or.inl hy')
    · exact fun hy => (mem_insert.mp hy).elim (fun h => h.symm ▸ (mem_sdiff.mp hxmem).1) (hsub ·)
  refine ⟨x, hxo, hshape, ?_⟩
  intro q hq
  obtain ⟨y, hy⟩ := z.hi b (z.fourSubset hbF) q (z.highSubset hq)
  obtain ⟨hyb, hyq⟩ := mem_inter.mp hy
  rw [hshape, mem_insert] at hyb
  rcases hyb with rfl | hyb
  · exact hyq
  · exact ((z.mem_outside.mp hyb) q hq hyq).elim

private theorem petals_disjoint (a b c : Edge) (ha : a.card = 3) (hb : b.card = 3)
    (hc : c.card = 3) (h : ((a ∪ b) ∪ c).card = 9) : Disjoint a b := by
  have hu := card_union_le (a ∪ b) c
  have hpair := card_union_add_card_inter a b
  have hz : (a ∩ b).card = 0 := by omega
  rw [disjoint_iff_inter_eq_empty, card_eq_zero.mp hz]

set_option maxHeartbeats 1800000 in
theorem splitParts (z : EqualityData) : Nonempty (SplitParts z) := by
  obtain ⟨hF, hG, hrank, _, _, hD, _⟩ := z.extremalRanks
  obtain ⟨hO, hBad, _⟩ := z.shape_counts hD hF hG hrank
  obtain ⟨b₀, b₁, hbne, hbs⟩ := card_eq_two.mp hBad
  have hb₀ : b₀ ∈ z.bad := by simp [hbs]
  have hb₁ : b₁ ∈ z.bad := by simp [hbs]
  obtain ⟨x, hxo, hb₀shape, hxall⟩ := z.bad_tip hD hO hb₀
  obtain ⟨y, hyo, hb₁shape, hyall⟩ := z.bad_tip hD hO hb₁
  have hxy : x ≠ y := by
    intro h
    exact hbne (by rw [hb₀shape, hb₁shape, h])
  let C : Edge := {x,y}
  have hC : C.card = 2 := by simp [C, hxy]
  have hCsub (q : Edge) (hq : q ∈ z.G) : C ⊆ q := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hxall q hq
    · obtain rfl := mem_singleton.mp ht
      exact hyall q hq
  obtain ⟨a₀, a₁, a₂, _, _, _, has⟩ := card_eq_three.mp hG
  have ha₀ : a₀ ∈ z.G := by simp [has]
  have ha₁ : a₁ ∈ z.G := by simp [has]
  have ha₂ : a₂ ∈ z.G := by simp [has]
  let A := a₀ \ C
  let B := a₁ \ C
  let T := a₂ \ C
  let U := (a₀ ∪ a₁) ∪ a₂
  have hA : A.card = 3 := by
    have h := card_sdiff_add_card_eq_card (hCsub a₀ ha₀)
    rw [hC, hrank a₀ ha₀] at h
    change A.card + 2 = 5 at h
    omega
  have hB : B.card = 3 := by
    have h := card_sdiff_add_card_eq_card (hCsub a₁ ha₁)
    rw [hC, hrank a₁ ha₁] at h
    change B.card + 2 = 5 at h
    omega
  have hT : T.card = 3 := by
    have h := card_sdiff_add_card_eq_card (hCsub a₂ ha₂)
    rw [hC, hrank a₂ ha₂] at h
    change T.card + 2 = 5 at h
    omega
  have hU : z.G.biUnion id = U := by
    ext t
    simp [has, U]
  have hOeq : z.outside = Uᶜ := by rw [outside, hU]
  have hU11 : U.card = 11 := by
    rw [hOeq, Finset.card_compl, Fintype.card_fin] at hO
    have hu14 : U.card ≤ 14 := by
      simpa using (card_le_univ U)
    omega
  have hCU : C ⊆ U := fun t ht =>
    mem_union_left _ (mem_union_left _ (hCsub a₀ ha₀ ht))
  have hrest : U \ C = (A ∪ B) ∪ T := by
    ext t
    by_cases ht : t ∈ C <;> simp [A,B,T,U,ht]
  have hsum : ((A ∪ B) ∪ T).card = 9 := by
    have h := card_sdiff_add_card_eq_card hCU
    rw [hrest,hC,hU11] at h
    omega
  have hAB : Disjoint A B := petals_disjoint A B T hA hB hT hsum
  have hAT : Disjoint A T := petals_disjoint A T B hA hT hB (by
    rw [show (A ∪ T) ∪ B = (A ∪ B) ∪ T by ac_rfl]; exact hsum)
  have hBT : Disjoint B T := petals_disjoint B T A hB hT hA (by
    rw [show (B ∪ T) ∪ A = (A ∪ B) ∪ T by ac_rfl]; exact hsum)
  have hdisO (e : Edge) (hs : e ⊆ U) : Disjoint e z.outside := by
    rw [disjoint_left, hOeq]
    exact fun t ht ho => (mem_compl.mp ho) (hs ht)
  have hAO : Disjoint A z.outside := hdisO A fun t ht =>
    mem_union_left _ (mem_union_left _ (mem_sdiff.mp ht).1)
  have hBO : Disjoint B z.outside := hdisO B fun t ht =>
    mem_union_left _ (mem_union_right _ (mem_sdiff.mp ht).1)
  have hTO : Disjoint T z.outside := hdisO T fun t ht =>
    mem_union_right _ (mem_sdiff.mp ht).1
  let c : Fin 2 → Fin 14 := ![x,y]
  let g : Fin 4 → Edge := ![A,B,T,z.outside]
  have hgood5 (p : Edge) (hp : p ∈ z.good) (q : Edge) (hq : q ∈ z.G) :
      (p ∩ q).card = 1 := by
    have hpF := (z.mem_good.mp hp).1
    exact z.clean_inter hp (z.highSubset hq)
      (fun e => disjoint_left.mp z.disjointFG hpF (e ▸ hq))
  have good_miss (p : Edge) (hp : p ∈ z.good) : Disjoint p C := by
    rw [disjoint_left]
    intro t htp htc
    have one (q : Edge) (hq : q ∈ z.G) : p ∩ q = {t} := by
      apply (eq_of_subset_of_card_le _ _).symm
      · intro v hv
        obtain rfl := mem_singleton.mp hv
        exact mem_inter.mpr ⟨htp,hCsub q hq htc⟩
      · rw [hgood5 p hp q hq, card_singleton]
    have cover : p ⊆ (p ∩ z.outside) ∪ {t} := by
      intro u hu
      by_cases huo : u ∈ z.outside
      · exact mem_union_left _ (mem_inter.mpr ⟨hu,huo⟩)
      · rw [z.mem_outside] at huo
        push Not at huo
        obtain ⟨q,hq,huq⟩ := huo
        have hm := mem_inter.mpr ⟨hu,huq⟩
        rw [one q hq] at hm
        exact mem_union_right _ hm
    have hc := (card_le_card cover).trans (card_union_le _ _)
    rw [z.clean_outside hD hG hp, card_singleton, (z.mem_F.mp (z.mem_good.mp hp).1).2] at hc
    omega
  have good_petal (p : Edge) (hp : p ∈ z.good) (q : Edge) (hq : q ∈ z.G) :
      (p ∩ (q \ C)).card = 1 := by
    have he : p ∩ (q \ C) = p ∩ q := by
      ext t
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun ⟨htp,htq,_⟩ => ⟨htp,htq⟩,
        fun ⟨htp,htq⟩ => ⟨htp,htq,disjoint_left.mp (good_miss p hp) htp⟩⟩
    rw [he, hgood5 p hp q hq]
  refine ⟨{
    core := c
    group := g
    outside_eq := rfl
    core_injective := ?_
    group_card := ?_
    group_disjoint := ?_
    core_not_group := ?_
    cover := ?_
    high_mem := ?_
    bad_mem := ?_
    good_meets := ?_
  }⟩
  · intro i j heq
    fin_cases i <;> fin_cases j <;> simp_all [c, Ne.symm hxy]
  · intro i
    fin_cases i <;> first | exact hA | exact hB | exact hT | exact hO
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact hAB | exact hAB.symm | exact hAT | exact hAT.symm | exact hAO | exact hAO.symm
      | exact hBT | exact hBT.symm | exact hBO | exact hBO.symm | exact hTO | exact hTO.symm
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [c, g, A, B, T, C, hxo, hyo]
  · intro t
    by_cases ht : t ∈ C
    · left
      rcases mem_insert.mp ht with rfl | ht
      · exact ⟨0,rfl⟩
      · obtain rfl := mem_singleton.mp ht
        exact ⟨1,rfl⟩
    right
    by_cases htu : t ∈ U
    · have hs : t ∈ (A ∪ B) ∪ T := hrest ▸ mem_sdiff.mpr ⟨htu,ht⟩
      rcases mem_union.mp hs with hs | hs
      · rcases mem_union.mp hs with hs | hs
        · exact ⟨0, hs⟩
        · exact ⟨1, hs⟩
      · exact ⟨2, hs⟩
    · refine ⟨3, ?_⟩
      change t ∈ z.outside
      rw [hOeq]
      exact mem_compl.mpr htu
  · intro i
    have high (q : Edge) (hq : q ∈ z.G) : (q \ C) ∪ C ∈ z.G := by
      rwa [sdiff_union_of_subset (hCsub q hq)]
    fin_cases i
    · exact high a₀ ha₀
    · exact high a₁ ha₁
    · exact high a₂ ha₂
  · intro i
    fin_cases i
    · exact hb₀shape ▸ hb₀
    · exact hb₁shape ▸ hb₁
  · intro p hp i
    fin_cases i
    · exact good_petal p hp a₀ ha₀
    · exact good_petal p hp a₁ ha₁
    · exact good_petal p hp a₂ ha₂
    · exact z.clean_outside hD hG hp

end EqualityData
end Mills017
