import Bisection16

namespace Design16.AdjacentObstruction
open Finset
abbrev Points := Finset (Fin 16)
abbrev Family := Finset Points

def deg (F : Family) (K P : Points) : ℕ :=
  (F.filter (fun B => P ⊆ B ∩ K)).card

private theorem le_total (F : Family) (K P : Points) : deg F K P ≤ F.card :=
  card_filter_le _ _

private theorem full {F : Family} {K P : Points} (h : deg F K P = F.card) :
    ∀ B ∈ F, P ⊆ B ∩ K := by
  have e : F.filter (fun B => P ⊆ B ∩ K) = F :=
    eq_of_subset_of_card_le (filter_subset _ _) (by simpa [deg] using h.ge)
  intro B hb
  rw [← e] at hb
  exact (mem_filter.mp hb).2

private theorem pos {F : Family} {K P B : Points} (hb : B ∈ F) (hP : P ⊆ B ∩ K) :
    0 < deg F K P :=
  card_pos.mpr ⟨B,mem_filter.mpr ⟨hb,hP⟩⟩

private theorem subset1 {x : Fin 16} {B : Points} (hx : x ∈ B) : ({x} : Points) ⊆ B :=
  singleton_subset_iff.mpr hx
private theorem subset2 {x y : Fin 16} {B : Points} (hx : x ∈ B) (hy : y ∈ B) :
    ({x,y} : Points) ⊆ B := by simpa [Finset.insert_subset_iff] using And.intro hx hy
private theorem other {X : Points} {x : Fin 16} (hx : x ∈ X) (hh : 1 < X.card) :
    ∃ y ∈ X, y ≠ x := by
  have h : 0 < (X.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y,hy⟩ := card_pos.mp h
  exact ⟨y, mem_of_mem_erase hy, ne_of_mem_erase hy⟩

theorem no_root_layer_impossible (K : Points) (F3 F4 F5 : Family)
    (f3 : F3.card = 3) (f4 : F4.card = 3) (f5 : F5.card = 9)
    (s3 : ∀ B ∈ F3, (B ∩ K).card = 3)
    (s4 : ∀ B ∈ F4, (B ∩ K).card = 4)
    (one : ∀ x ∈ K, deg F3 K {x} + 3 * deg F4 K {x} + 6 * deg F5 K {x} = 45)
    (two : ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      deg F3 K {x,y} + 2 * deg F4 K {x,y} + 3 * deg F5 K {x,y} = 15) : False := by
  classical
  have d3one (x : Fin 16) (hx : x ∈ K) : deg F3 K {x} = 0 ∨ deg F3 K {x} = 3 := by
    have h := one x hx
    have hb := le_total F3 K {x}
    omega
  obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0 < F3.card)
  have hz (B : Points) (hB : B ∈ F3) : A ∩ K = B ∩ K := by
    apply eq_of_subset_of_card_le
    · intro x hx
      have h := d3one x (mem_inter.mp hx).2
      have hp := pos hA (subset1 hx)
      have hfull : deg F3 K {x} = F3.card := by omega
      exact singleton_subset_iff.mp (full hfull B hB)
    · rw [s3 B hB, s3 A hA]
  have d3two (x y : Fin 16) : deg F3 K {x,y} = 0 ∨ deg F3 K {x,y} = 3 := by
    by_cases h : ({x,y} : Points) ⊆ A ∩ K
    · right
      unfold deg
      have e : F3.filter (fun B => ({x,y} : Points) ⊆ B ∩ K) = F3 := by
        ext B
        simp only [mem_filter, and_iff_left_iff_imp]
        intro hB
        exact (hz B hB) ▸ h
      rw [e,f3]
    · left
      unfold deg
      apply card_eq_zero.mpr
      ext B
      simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hB hh
      exact h ((hz B hB).symm ▸ hh)
  have d4two (x y : Fin 16) (hx : x ∈ K) (hy : y ∈ K) (hn : x ≠ y) :
      deg F4 K {x,y} = 0 ∨ deg F4 K {x,y} = 3 := by
    have he := two x hx y hy hn
    have hb := le_total F4 K {x,y}
    rcases d3two x y with h | h <;> omega
  have d4one (x : Fin 16) (hx : x ∈ K) : deg F4 K {x} = 0 ∨ deg F4 K {x} = 3 := by
    by_cases e : deg F4 K {x} = 0
    · exact Or.inl e
    right
    obtain ⟨B,hB⟩ := card_pos.mp (by unfold deg at e; omega :
      0 < (F4.filter (fun B => ({x} : Points) ⊆ B ∩ K)).card)
    obtain ⟨hBF, hxs⟩ := mem_filter.mp hB
    have hxB := singleton_subset_iff.mp hxs
    obtain ⟨y,hy,hyx⟩ := other hxB (by rw [s4 B hBF]; decide)
    have hpair := d4two x y hx (mem_inter.mp hy).2 (Ne.symm hyx)
    have hp := pos hBF (subset2 hxB hy)
    have hfull : deg F4 K {x,y} = F4.card := by omega
    have hfilter : F4.filter (fun B => ({x} : Points) ⊆ B ∩ K) = F4 := by
      ext C
      simp only [mem_filter, and_iff_left_iff_imp]
      intro hC
      have hh := full hfull C hC
      exact subset1 (hh (by simp))
    unfold deg
    rw [hfilter,f4]
  have d5at (x : Fin 16) (hx : x ∈ A ∩ K) : deg F5 K {x} = 7 ∧ deg F4 K {x} = 0 := by
    have hk := (mem_inter.mp hx).2
    have he := one x hk
    have h3 := d3one x hk
    have hp := pos hA (subset1 hx)
    rcases d4one x hk with h | h <;> omega
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [s3 A hA]; decide : 0 < (A ∩ K).card)
  obtain ⟨y,hy,hyx⟩ := other hx (by rw [s3 A hA]; decide)
  have h3 := d3two x y
  have h3p := pos hA (subset2 hx hy)
  have hx' := d5at x hx
  have hy' := d5at y hy
  have h4 : deg F4 K {x,y} ≤ deg F4 K {x} := by
    apply card_le_card
    intro B hB
    obtain ⟨hB,hP⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨hB,subset1 (hP (by simp))⟩
  have h5 := two x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 (Ne.symm hyx)
  let Fx := F5.filter (fun B => ({x} : Points) ⊆ B ∩ K)
  let Fy := F5.filter (fun B => ({y} : Points) ⊆ B ∩ K)
  have hxy : Fx ∩ Fy = F5.filter (fun B => ({x,y} : Points) ⊆ B ∩ K) := by
    ext B
    simp [Fx,Fy,Finset.insert_subset_iff]
    tauto
  have hu : (Fx ∪ Fy).card ≤ 9 := by
    rw [← f5]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hsum := card_union_add_card_inter Fx Fy
  rw [hxy] at hsum
  change (Fx ∪ Fy).card + deg F5 K {x,y} = deg F5 K {x} + deg F5 K {y} at hsum
  omega



private theorem pair_sum (F : Family) (K : Points) (x : Fin 16) (t : ℕ)
    (sz : ∀ B ∈ F, (B ∩ K).card = t) :
    (∑ y ∈ K.erase x, deg F K {x,y}) = (t-1) * deg F K {x} := by
  classical
  calc
    _ = ∑ B ∈ F, ((K.erase x).filter (fun y => ({x,y} : Points) ⊆ B ∩ K)).card := by
      simp only [deg, card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ = ∑ B ∈ F, if ({x} : Points) ⊆ B ∩ K then t-1 else 0 := by
      apply sum_congr rfl
      intro B hB
      by_cases h : x ∈ B ∩ K
      · have e : (K.erase x).filter (fun y => ({x,y} : Points) ⊆ B ∩ K) = (B ∩ K).erase x := by
          ext y
          simp [Finset.insert_subset_iff, h, and_assoc]
        rw [e, card_erase_of_mem h, sz B hB]
        simp [h]
      · have e : (K.erase x).filter (fun y => ({x,y} : Points) ⊆ B ∩ K) = ∅ := by
          ext y
          simp only [mem_filter, notMem_empty, iff_false]
          exact fun hh => h (hh.2 (by simp))
        rw [e]
        simp [h]
    _ = _ := by
      rw [← sum_filter]
      simp [deg, mul_comm]

theorem no_root_pair_equations_impossible (K : Points) (F3 F4 F5 : Family)
    (hk : K.card = 7)
    (f3 : F3.card = 3) (f4 : F4.card = 3) (f5 : F5.card = 9)
    (s3 : ∀ B ∈ F3, (B ∩ K).card = 3)
    (s4 : ∀ B ∈ F4, (B ∩ K).card = 4)
    (s5 : ∀ B ∈ F5, (B ∩ K).card = 5)
    (two : ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      deg F3 K {x,y} + 2 * deg F4 K {x,y} + 3 * deg F5 K {x,y} = 15) : False := by
  apply no_root_layer_impossible K F3 F4 F5 f3 f4 f5 s3 s4 _ two
  intro x hx
  have he : (∑ y ∈ K.erase x,
      (deg F3 K {x,y} + 2 * deg F4 K {x,y} + 3 * deg F5 K {x,y})) = 6 * 15 := by
    rw [sum_congr rfl (fun y hy => two x hx y (mem_of_mem_erase hy) (Ne.symm (ne_of_mem_erase hy)))]
    simp [card_erase_of_mem hx, hk]
  simp only [sum_add_distrib, ← mul_sum] at he
  rw [pair_sum F3 K x 3 s3, pair_sum F4 K x 4 s4, pair_sum F5 K x 5 s5] at he
  omega




def layer (D : Family) (K : Points) (x y : Fin 16) (j : ℕ) : Family :=
  D.filter (fun B => x ∉ B ∧ y ∉ B ∧ (B ∩ K).card = j)

def allowed (K : Points) (x y : Fin 16) (B : Points) : Prop :=
  let j := (B ∩ K).card
  if x ∈ B ∧ y ∈ B then j = 1 ∨ j = 4 else
  if x ∈ B ∨ y ∈ B then j = 3 else j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5

private theorem weight25 (D : Family) (hd : Bisection.Design D) (K P : Points)
    (hk : K.card = 7) (hp : P.card = 2) (hPK : P ⊆ K) :
    (∑ B ∈ D, if P ⊆ B ∩ K then (B ∩ K).card - 2 else 0) = 25 := by
  classical
  calc
    _ = ∑ B ∈ D, ((K \ P).filter (fun z => insert z P ⊆ B)).card := by
      apply sum_congr rfl
      intro B hB
      by_cases h : P ⊆ B ∩ K
      · have e : (K \ P).filter (fun z => insert z P ⊆ B) = (B ∩ K) \ P := by
          ext z
          have h' : P ⊆ B := h.trans inter_subset_left
          simp [Finset.insert_subset_iff, h', and_assoc, and_left_comm]
          tauto
        rw [e, ite_eq_left h, card_sdiff_of_subset h, hp]
      · have e : (K \ P).filter (fun z => insert z P ⊆ B) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          have hs := (mem_filter.mp hz).2
          exact h (fun i hi => mem_inter.mpr ⟨hs (mem_insert_of_mem hi),hPK hi⟩)
        rw [e, ite_eq_right h, card_empty]
    _ = ∑ z ∈ K \ P, Bisection.through D (insert z P) := by
      simp only [Bisection.through, card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ = _ := by
      have h5 (z : Fin 16) (hz : z ∈ K \ P) : Bisection.through D (insert z P) = 5 := by
        apply hd.2
        rw [card_insert_of_notMem (mem_sdiff.mp hz).2, hp]
      rw [sum_congr rfl h5]
      simp [card_sdiff_of_subset hPK,hk,hp]

private theorem deg_layer_sum (D : Family) (K P : Points) (x y : Fin 16) (j : ℕ) :
    deg (layer D K x y j) K P =
      ∑ B ∈ D, if x ∉ B ∧ y ∉ B ∧ (B ∩ K).card = j ∧ P ⊆ B ∩ K then 1 else 0 := by
  rw [← sum_filter]
  simp only [deg, layer, filter_filter, and_assoc, sum_const, smul_eq_mul, mul_one]

private theorem physical_weight_split (D : Family) (K P : Points) (x y : Fin 16)
    (hPK : P ⊆ K) (hp : P.card = 2)
    (types : ∀ B ∈ D, allowed K x y B) :
    (∑ B ∈ D, if P ⊆ B ∩ K then (B ∩ K).card - 2 else 0) =
      Bisection.through D (insert x P) + Bisection.through D (insert y P) +
      (deg (layer D K x y 3) K P + 2 * deg (layer D K x y 4) K P +
        3 * deg (layer D K x y 5) K P) := by
  classical
  simp only [deg_layer_sum, Bisection.through, card_eq_sum_ones, sum_filter,
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro B hb
  have ht := types B hb
  by_cases hPB : P ⊆ B
  · have hh : P ⊆ B ∩ K := fun i hi => mem_inter.mpr ⟨hPB hi,hPK hi⟩
    have hle := card_le_card hh
    rw [hp] at hle
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · simp [allowed, hx, hy] at ht
      simp [Finset.insert_subset_iff, hPB, hh, hx, hy]
      omega
    · simp [allowed, hx, hy] at ht
      simp [Finset.insert_subset_iff, hPB, hh, hx, hy, ht]
    · simp [allowed, hx, hy] at ht
      simp [Finset.insert_subset_iff, hPB, hh, hx, hy, ht]
    · simp [allowed, hx, hy] at ht
      rcases ht with ht | ht | ht | ht <;>
        simp [Finset.insert_subset_iff, hPB, hh, hx, hy, ht]
  · have hh : ¬ P ⊆ B ∩ K := fun h => hPB (h.trans inter_subset_left)
    simp [Finset.insert_subset_iff, hPB, hh]

theorem physical_profile_impossible (D : Family) (hd : Bisection.Design D)
    (K : Points) (hk : K.card = 7) (x y : Fin 16) (hx : x ∉ K) (hy : y ∉ K)
    (types : ∀ B ∈ D, allowed K x y B)
    (f3 : (layer D K x y 3).card = 3)
    (f4 : (layer D K x y 4).card = 3)
    (f5 : (layer D K x y 5).card = 9) : False := by
  apply no_root_pair_equations_impossible K _ _ _ hk f3 f4 f5
  · exact fun B hB => (mem_filter.mp hB).2.2.2
  · exact fun B hB => (mem_filter.mp hB).2.2.2
  · exact fun B hB => (mem_filter.mp hB).2.2.2
  intro i hi j hj hij
  let P : Points := {i,j}
  have hP : P ⊆ K := subset2 hi hj
  have hp : P.card = 2 := by simp [P, hij]
  have hX : Bisection.through D (insert x P) = 5 := by
    apply hd.2
    rw [card_insert_of_notMem (fun h => hx (hP h)),hp]
  have hY : Bisection.through D (insert y P) = 5 := by
    apply hd.2
    rw [card_insert_of_notMem (fun h => hy (hP h)),hp]
  have h := physical_weight_split D K P x y hP hp types
  rw [weight25 D hd K P hk hp hP,hX,hY] at h
  dsimp only [P] at h
  omega

end Design16.AdjacentObstruction


