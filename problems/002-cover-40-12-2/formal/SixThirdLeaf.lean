import SixThirdData

/-! Numeric rank-four domain and the unique rank-five boundary contradiction. -/
namespace CoverForty.SixThird

open Finset Incidence SmallCore BranchPrice PackingSearch GradedPrice
open FivePacking (support support_card_le)

private theorem choose_complete (L : List Block) {n : ℕ} {R : Mask}
    (sub : R ⊆ L.toFinset) (size : R.card = n) :
    ∃ m ∈ chooseMasks L n, maskRow m = R := by
  induction L generalizing n R with
  | nil =>
    have e : R = ∅ := by simpa using sub
    subst R
    have hz : n = 0 := by simpa using size.symm
    subst n
    exact ⟨0,by simp [chooseMasks],maskRow_zero⟩
  | cons i is ih =>
    cases n with
    | zero =>
      have eq : R = ∅ := card_eq_zero.mp size
      exact ⟨0,by simp [chooseMasks],maskRow_zero.trans eq.symm⟩
    | succ n =>
      by_cases hi : i ∈ R
      · have narrower : R.erase i ⊆ is.toFinset := by
          intro x hx
          have h := List.mem_toFinset.mp (sub (mem_of_mem_erase hx))
          rcases List.mem_cons.mp h with e | h
          · exact False.elim ((mem_erase.mp hx).1 e)
          · exact List.mem_toFinset.mpr h
        have card : (R.erase i).card = n := by
          have := card_erase_add_one hi
          omega
        obtain ⟨m,hm,eq⟩ := ih narrower card
        refine ⟨m ||| 2^i.val,?_,?_⟩
        · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨m,hm,rfl⟩))
        · rw [maskRow_add_bit,eq,insert_erase hi]
      · have narrower : R ⊆ is.toFinset := by
          intro x hx
          have h := List.mem_toFinset.mp (sub hx)
          rcases List.mem_cons.mp h with rfl | h
          · exact False.elim (hi hx)
          · exact List.mem_toFinset.mpr h
        obtain ⟨m,hm,eq⟩ := ih narrower size
        exact ⟨m,List.mem_append.mpr (Or.inr hm),eq⟩

private theorem and_ne_zero {a b : ℕ} (h : (maskRow a ∩ maskRow b).Nonempty) :
    a &&& b ≠ 0 := by
  rw [← maskRow_and] at h
  intro bad
  rw [bad,maskRow_zero] at h
  exact Finset.not_nonempty_empty h

private theorem charge_raw (xs : List ℕ) (r : ℕ) :
    prefixCharge (rowsOfMasks xs) (maskRow r) = (xs.map (maskExtra r)).sum := by
  have eq : maskExtra r = fun m => rowExcess (maskRow r) (maskRow m) :=
    funext (fun m => maskExtra_eq r m)
  simp [eq,prefixCharge,rowsOfMasks,List.map_map,Function.comp_def]

private def rootTest (m : ℕ) : Prop :=
  (∀ j : Fin 6, codes j &&& m ≠ 0) → (∑ j : Fin 6, maskExtra (codes j) m) ≤ 2 →
    m ∈ rootPool

private instance (m : ℕ) : Decidable (rootTest m) := by unfold rootTest; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pool_checked :
    ∀ m ∈ chooseMasks (List.finRange 15) 4, rootTest m := by decide +kernel

theorem root_possible {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin 6 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core j = T) : State [] rootPool := by
  obtain ⟨F,real,sz,dom⟩ := structural_pool full cov slots realizes all
  refine ⟨F,real,by simp [support],?_,sz⟩
  intro T ht
  obtain ⟨size,_,allHits,cost⟩ := dom T ht
  obtain ⟨m,hm,rfl⟩ := choose_complete (List.finRange 15)
    (by intro i _; exact List.mem_toFinset.mpr (List.mem_finRange _)) size
  have raw : (∑ j : Fin 6, maskExtra (codes j) m) ≤ 2 := by
    simp only [maskExtra_eq]
    exact cost
  have enters := pool_checked m hm (fun j => and_ne_zero (allHits j)) raw
  exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem enters))

private def axes : List ℕ := List.ofFn codes ++ terminal

private def tight : List ℕ :=
  [29,102,394,673,1345,1554,2256,2352,2632,2820,3112,3204]

private def offAxis : List Block := (List.finRange 15).filter (· ≠ 11)

private def forcedTest (m : ℕ) : Prop :=
  (∀ r ∈ axes, r &&& m ≠ 0) → ∃ r ∈ tight, r &&& m = r

private instance (m : ℕ) : Decidable (forcedTest m) := by
  unfold forcedTest
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem forced_checked : ∀ m ∈ chooseMasks offAxis 5, forcedTest m := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem charges_checked : ∀ r ∈ tight, r ∈ axes ∧ maskRank r = 4 ∧
    ((baseCodes ++ terminal).map (maskExtra r)).sum = 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem terminal_rows : rowsOfMasks (baseCodes ++ terminal) =
    base + (support terminal).val := by
  have h : (terminal.map maskRow).Nodup := by decide +kernel
  simp only [base,rowsOfMasks,support,List.map_append]
  rw [← List.dedup_eq_self.mpr h]
  simp

set_option maxRecDepth 100000 in
theorem boundary_refuted : ¬ State terminal [] := by
  rintro ⟨F,real,sub,sup,sz⟩
  have eq : F = support terminal := eq_of_subset_of_card_le
    (by simpa [support] using sup) (card_le_card sub)
  have eight : (support terminal).card = 8 := by decide +kernel
  subst F
  have bound := realized_boundary real eight
  rw [← terminal_rows] at bound
  obtain ⟨M,hm,off⟩ := bound.avoids_coordinate 11
  obtain ⟨members,fit⟩ := mem_filter.mp hm
  obtain ⟨_,size⟩ := mem_powersetCard.mp members
  obtain ⟨m,hmcode,rfl⟩ := choose_complete offAxis (by
    intro i hi
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _,by
      simpa using (fun eq : i = 11 => off (eq ▸ hi))⟩)) size
  have listed (r : ℕ) (hr : r ∈ axes) : maskRow r ∈ (rowsOfMasks (baseCodes ++ terminal)).toFinset := by
    have hr' : r ∈ baseCodes ++ terminal := by
      rcases List.mem_append.mp hr with a | b
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl a)))
      · exact List.mem_append.mpr (Or.inr b)
    simpa [rowsOfMasks] using List.mem_map_of_mem (f := maskRow) hr'
  have rawHits (r : ℕ) (hr : r ∈ axes) : r &&& m ≠ 0 :=
    and_ne_zero (fit.1 _ (listed r hr)).1
  obtain ⟨r,hr,contain⟩ := forced_checked m hmcode rawHits
  obtain ⟨axis,rk,spend⟩ := charges_checked r hr
  have sub : maskRow r ⊆ maskRow m := maskRow_subset contain
  have charge := (fit.1 _ (listed r axis)).2
  rw [protectedRoom,charge_raw,spend] at charge
  rw [rowExcess,inter_eq_left.mpr sub,← maskRank_eq,rk] at charge
  omega

#print axioms root_possible
#print axioms boundary_refuted

end CoverForty.SixThird
