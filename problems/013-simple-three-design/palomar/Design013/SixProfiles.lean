module

public import Design013.SaturatedFive
public import Design013.SixMatching

@[expose] public section

open Finset
namespace Design16.FourthOrder.SixProfiles

def through (F : Finset Points) (R : Points) := F.filter (R ⊆ ·)
private def hist (F : Finset Points) (K : Points) (i : ℕ) :=
  (F.filter (fun B => (K ∩ B).card = i)).card

theorem moment (F : Finset Points) (K R : Points) (j : ℕ)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hd : Disjoint R K) (hj : R.card + j ≤ 3) :
    (∑ B ∈ through F R, (K ∩ B).card.choose j) =
      K.card.choose j * multiplicity (R.card + j) := by
  rw [← Design16.OddDerived.moments]
  calc
    _ = ∑ _P ∈ K.powersetCard j, multiplicity (R.card + j) := by
      apply sum_congr rfl
      intro P hp
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hp
      have he : (R ∪ P).card = R.card + j := by
        rw [card_union_of_disjoint (hd.mono_right hs), hc]
      have hf : (through F R).filter (P ⊆ ·) = F.filter ((R ∪ P) ⊆ ·) := by
        ext B
        simp only [through, mem_filter, union_subset_iff]
        tauto
      change ((through F R).filter (P ⊆ ·)).card = _
      rw [hf]
      have h := lower F id sz bal (R ∪ P) (by rwa [he])
      rwa [he] at h
    _ = _ := by simp [card_powersetCard]

private theorem expand (F : Finset Points) (K : Points) (j : ℕ)
    (bound : ∀ B ∈ F, (K ∩ B).card ≤ 6)
    (avoid : ∀ B ∈ F, (K ∩ B).card ≠ 5) :
    (∑ B ∈ F, (K ∩ B).card.choose j) =
      (0 : Nat).choose j * hist F K 0 + (1 : Nat).choose j * hist F K 1 +
      (2 : Nat).choose j * hist F K 2 + (3 : Nat).choose j * hist F K 3 +
      (4 : Nat).choose j * hist F K 4 + (6 : Nat).choose j * hist F K 6 := by
  classical
  calc
    _ = ∑ B ∈ F,
        ((0 : Nat).choose j * (if (K ∩ B).card = 0 then 1 else 0) +
         (1 : Nat).choose j * (if (K ∩ B).card = 1 then 1 else 0) +
         (2 : Nat).choose j * (if (K ∩ B).card = 2 then 1 else 0) +
         (3 : Nat).choose j * (if (K ∩ B).card = 3 then 1 else 0) +
         (4 : Nat).choose j * (if (K ∩ B).card = 4 then 1 else 0) +
         (6 : Nat).choose j * (if (K ∩ B).card = 6 then 1 else 0)) := by
      apply sum_congr rfl
      intro B hb
      have h := bound B hb
      have hne := avoid B hb
      interval_cases e : (K ∩ B).card <;> simp_all
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, hist]

private theorem hist_ineq (F : Finset Points) (K : Points) (x y : Fin 16) (i : ℕ) :
    hist (through F {x, y}) K i ≤ hist (through F {x}) K i ∧
    hist (through F {x, y}) K i ≤ hist (through F {y}) K i ∧
    hist (through F {x}) K i + hist (through F {y}) K i ≤
      hist F K i + hist (through F {x, y}) K i := by
  let X := (through F {x}).filter (fun B => (K ∩ B).card = i)
  let Y := (through F {y}).filter (fun B => (K ∩ B).card = i)
  have hi : X ∩ Y = (through F {x, y}).filter (fun B => (K ∩ B).card = i) := by
    ext B
    simp only [X, Y, through, mem_filter, mem_inter, insert_subset_iff, singleton_subset_iff]
    tauto
  change _ ≤ X.card ∧ _ ≤ Y.card ∧ X.card + Y.card ≤ _ + _
  unfold hist
  rw [← hi]
  refine ⟨card_le_card inter_subset_left, card_le_card inter_subset_right, ?_⟩
  have hu : X ∪ Y ⊆ F.filter (fun B => (K ∩ B).card = i) := by
    intro B hb
    simp only [X, Y, through, mem_filter, mem_union] at hb ⊢
    tauto
  have h := card_le_card hu
  have hh := card_union_add_card_inter X Y
  omega

def layer (F : Finset Points) (K R : Points) (j : ℕ) : Finset Points :=
  F.filter (fun B => R ⊆ B ∧ (K ∩ B).card = j)

def count (F : Finset Points) (K R : Points) (j : ℕ) : ℕ := (layer F K R j).card

def histogram (F : Finset Points) (K R : Points) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (count F K R 0, count F K R 1, count F K R 2, count F K R 3, count F K R 4)

private theorem count_eq (F : Finset Points) (K R : Points) (j : ℕ) :
    count F K R j = hist (through F R) K j := by
  unfold count hist
  congr 1
  ext B
  simp only [layer, through, mem_filter, and_assoc]

theorem countMoment (F : Finset Points) (K R : Points) (j : ℕ)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hd : Disjoint R K) (hj : R.card + j ≤ 3)
    (hbound : ∀ B ∈ F, R ⊆ B → (K ∩ B).card ≤ 4) :
    (0 : ℕ).choose j * count F K R 0 + (1 : ℕ).choose j * count F K R 1 +
      (2 : ℕ).choose j * count F K R 2 + (3 : ℕ).choose j * count F K R 3 +
      (4 : ℕ).choose j * count F K R 4 =
        K.card.choose j * multiplicity (R.card + j) := by
  have bound (B : Points) (hb : B ∈ through F R) : (K ∩ B).card ≤ 4 :=
    hbound B (mem_filter.mp hb).1 (mem_filter.mp hb).2
  have h := (expand (through F R) K j (fun B hb => le_trans (bound B hb) (by decide))
    (fun B hb => Nat.ne_of_lt (lt_of_le_of_lt (bound B hb) (by decide)))).symm.trans
    (moment F K R j sz bal hd hj)
  have empty : (through F R).filter (fun B => (K ∩ B).card = 6) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro B hb
    have hh := bound B (mem_filter.mp hb).1
    have he := (mem_filter.mp hb).2
    omega
  have zero : hist (through F R) K 6 = 0 := by simp [hist, empty]
  simpa only [zero, mul_zero, add_zero, ← count_eq] using h

structure Profiles (F : Finset Points) (K : Points) (x y : Fin 16) : Prop where
  joint : histogram F K {x, y} = (0, 0, 12, 2, 0)
  cases :
    let h := histogram F K
    (h ∅ = (3, 6, 18, 48, 3) ∧ h {x} = (0, 6, 12, 16, 0) ∧ h {y} = (2, 0, 18, 14, 0)) ∨
    (h ∅ = (3, 6, 18, 48, 3) ∧ h {x} = (1, 3, 15, 15, 0) ∧ h {y} = (1, 3, 15, 15, 0)) ∨
    (h ∅ = (3, 6, 18, 48, 3) ∧ h {x} = (2, 0, 18, 14, 0) ∧ h {y} = (0, 6, 12, 16, 0)) ∨
    (h ∅ = (4, 2, 24, 44, 4) ∧ h {x} = (1, 2, 18, 12, 1) ∧ h {y} = (2, 0, 18, 14, 0)) ∨
    (h ∅ = (4, 2, 24, 44, 4) ∧ h {x} = (2, 0, 18, 14, 0) ∧ h {y} = (1, 2, 18, 12, 1)) ∨
    (h ∅ = (4, 2, 24, 44, 4) ∧ h {x} = (2, 0, 18, 14, 0) ∧ h {y} = (2, 0, 18, 14, 0))

theorem anchor_core (F : Finset Points) (K : Points) (x y : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hx : x ∉ K) (hxy : x ≠ y)
    (ha : insert x K ∈ F) (hb : insert y K ∈ F) :
    F.filter (K ⊆ ·) = {insert x K, insert y K} := by
  classical
  let A := insert x K
  let B := insert y K
  have ab : A ≠ B := by
    intro e
    have h : x ∈ B := e ▸ mem_insert_self _ _
    simp [B, hxy, hx] at h
  have core : through F K = {A, B} := by
    apply Subset.antisymm
    · intro C hC
      obtain ⟨hc, hkc⟩ := mem_filter.mp hC
      by_cases ca : C = A
      · simp [ca]
      have eqsix (E : Points) (hE : E ∈ F) (he : K ⊆ E) (ea : E ≠ A) :
          (E ∩ A).card = 6 := by
        have hs : K ⊆ E ∩ A := subset_inter he (subset_insert _ _)
        have ht := card_le_card hs
        have hn : (E ∩ A).card < 7 := by
          rw [← sz A ha]
          apply card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨inter_subset_right, ?_⟩
          intro eqq
          apply ea
          apply (eq_of_subset_of_card_le ?_ ?_).symm
          · exact eqq ▸ inter_subset_left
          · rw [sz E hE, sz A ha]
        omega
      have hs : {C, B} ⊆ F.filter (fun E => (E ∩ A).card = 6) := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
        exact ⟨⟨hc, eqsix C hc hkc ca⟩,
          ⟨hb, eqsix B hb (subset_insert _ _) ab.symm⟩⟩
      have hd : (F.filter (fun E => (E ∩ A).card = 6)).card ≤ 1 :=
        Design16.SixMatching.physical_degree_le_one F sz bal A ha
      have hm := card_le_card hs
      by_contra hn
      have cb : C ≠ B := by intro e; exact hn (by simp [e])
      rw [card_pair cb] at hm
      omega
    · simp only [insert_subset_iff, singleton_subset_iff, through, mem_filter]
      exact ⟨⟨ha, subset_insert _ _⟩, ⟨hb, subset_insert _ _⟩⟩
  exact core

theorem other_overlap (F : Finset Points) (K : Points) (x y : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hx : x ∉ K) (hxy : x ≠ y)
    (ha : insert x K ∈ F) (hb : insert y K ∈ F)
    (E : Points) (he : E ∈ F) (hE1 : E ≠ insert x K) (hE2 : E ≠ insert y K) :
    (K ∩ E).card ≤ 4 := by
  have hcore := anchor_core F K x y sz bal hk hx hxy ha hb
  have hab : insert x K ≠ insert y K := by
    intro eq
    have h : x ∈ insert y K := eq ▸ mem_insert_self _ _
    simp [hxy, hx] at h
  have hsize : (F.filter (K ⊆ ·)).card = 2 := by rw [hcore, card_pair hab]
  have av := doubled_six_no_five_overlap F K E sz bal hk hsize he
  have hle : (K ∩ E).card ≤ 6 := by
    simpa [hk] using card_le_card (inter_subset_left : K ∩ E ⊆ K)
  have hne : (K ∩ E).card ≠ 6 := by
    intro hc
    have hsub : K ⊆ E := inter_eq_left.mp
      (eq_of_subset_of_card_le inter_subset_left (by omega))
    have hm : E ∈ F.filter (K ⊆ ·) := mem_filter.mpr ⟨he, hsub⟩
    rw [hcore] at hm
    simp [hE1, hE2] at hm
  omega

private theorem classify_rows (k a b c d t0 t1 t2 t3 x1 x2 x3 y1 y2 y3 : ℕ)
    (total0 : t0 = k) (total1 : t1 + 4*k = 18)
    (total2 : t2 = 6*k) (total3 : t3 + 4*k = 60)
    (xone : x1 + 3*a + b = 6) (xtwo : x2 = 12 + 3*a + 3*b)
    (xthree : x3 + a + 3*b = 16)
    (yone : y1 + 3*c + d = 6) (ytwo : y2 = 12 + 3*c + 3*d)
    (ythree : y3 + c + 3*d = 16)
    (cases : (k = 3 ∧ b = 0 ∧ d = 0 ∧ a+c = 2) ∨
       (k = 4 ∧ b+d = 1 ∧ a+c = 3) ∨
       (k = 4 ∧ b = 0 ∧ d = 0 ∧ a = 2 ∧ c = 2)) :
    let t := (t0, t1, t2, t3, k)
    let x := (a, x1, x2, x3, b)
    let y := (c, y1, y2, y3, d)
    (t = (3, 6, 18, 48, 3) ∧ x = (0, 6, 12, 16, 0) ∧ y = (2, 0, 18, 14, 0)) ∨
    (t = (3, 6, 18, 48, 3) ∧ x = (1, 3, 15, 15, 0) ∧ y = (1, 3, 15, 15, 0)) ∨
    (t = (3, 6, 18, 48, 3) ∧ x = (2, 0, 18, 14, 0) ∧ y = (0, 6, 12, 16, 0)) ∨
    (t = (4, 2, 24, 44, 4) ∧ x = (1, 2, 18, 12, 1) ∧ y = (2, 0, 18, 14, 0)) ∨
    (t = (4, 2, 24, 44, 4) ∧ x = (2, 0, 18, 14, 0) ∧ y = (1, 2, 18, 12, 1)) ∨
    (t = (4, 2, 24, 44, 4) ∧ x = (2, 0, 18, 14, 0) ∧ y = (2, 0, 18, 14, 0)) := by
  dsimp only
  rcases cases with ⟨hk, hb, hd, hac⟩ | ⟨hk, hbd, hac⟩ | ⟨hk, hb, hd, ha, hc⟩
  · have ha : a ≤ 2 := by omega
    interval_cases a
    · left
      simp only [Prod.mk.injEq, true_and]
      repeat' apply And.intro
      all_goals omega
    · right; left
      simp only [Prod.mk.injEq, true_and]
      repeat' apply And.intro
      all_goals omega
    · right; right; left
      simp only [Prod.mk.injEq, true_and]
      repeat' apply And.intro
      all_goals omega
  · have hb : b ≤ 1 := by omega
    interval_cases b
    · right; right; right; right; left
      simp only [Prod.mk.injEq, and_true]
      repeat' apply And.intro
      all_goals omega
    · right; right; right; left
      simp only [Prod.mk.injEq, and_true]
      repeat' apply And.intro
      all_goals omega
  · right; right; right; right; right
    simp only [Prod.mk.injEq]
    repeat' apply And.intro
    all_goals omega

set_option maxHeartbeats 300000 in
theorem classify (F : Finset Points) (K : Points) (x y : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hx : x ∉ K) (hy : y ∉ K) (hxy : x ≠ y)
    (ha : insert x K ∈ F) (hb : insert y K ∈ F) : Profiles F K x y := by
  classical
  let A := insert x K
  let B := insert y K
  have ab : A ≠ B := by
    intro e
    have h : x ∈ B := e ▸ mem_insert_self _ _
    simp [B, hxy, hx] at h
  have core : through F K = {A, B} := anchor_core F K x y sz bal hk hx hxy ha hb
  have hcore : (through F K).card = 2 := by rw [core, card_pair ab]
  have bnd (E : Points) (_ : E ∈ F) : (K ∩ E).card ≤ 6 := by
    simpa [hk] using card_le_card (inter_subset_left : K ∩ E ⊆ K)
  have av (E : Points) (hE : E ∈ F) : (K ∩ E).card ≠ 5 :=
    doubled_six_no_five_overlap F K E sz bal hk hcore hE
  have h6 (R : Points) :
      hist (through F R) K 6 = (({A, B} : Finset Points).filter (R ⊆ ·)).card := by
    unfold hist
    congr 1
    rw [← core]
    ext E
    have eqv : (K ∩ E).card = 6 ↔ K ⊆ E := by
      constructor
      · intro h
        have eq : K ∩ E = K := eq_of_subset_of_card_le inter_subset_left (by rw [hk, h])
        exact inter_eq_left.mp eq
      · intro h; rw [inter_eq_left.mpr h, hk]
    simp only [through, mem_filter, eqv]
    tauto
  have empty_disj : Disjoint (∅ : Points) K := by simp
  have x_disj : Disjoint ({x} : Points) K := by simpa using hx
  have y_disj : Disjoint ({y} : Points) K := by simpa using hy
  have xy_disj : Disjoint ({x,y} : Points) K := by simp [hx, hy]
  have h6t : hist (through F ∅) K 6 = 2 := by simpa [ab] using h6 ∅
  have h6x : hist (through F {x}) K 6 = 1 := by simpa [A, B, hxy, hx, hy, Finset.filter_insert, Finset.filter_singleton] using h6 {x}
  have h6y : hist (through F {y}) K 6 = 1 := by simpa [A, B, hxy, Ne.symm hxy, hx, hy, Finset.filter_insert, Finset.filter_singleton] using h6 {y}
  have h6j : hist (through F {x,y}) K 6 = 0 := by simpa [A, B, hxy, Ne.symm hxy, hx, hy, Finset.filter_insert, Finset.filter_singleton, insert_subset_iff] using h6 {x,y}
  have m (R : Points) (j : ℕ) (hd : Disjoint R K) (hj : R.card + j ≤ 3) :=
    (expand (through F R) K j (fun E he => bnd E (mem_filter.mp he).1)
      (fun E he => av E (mem_filter.mp he).1)).symm.trans (moment F K R j sz bal hd hj)
  have t0 := m ∅ 0 empty_disj (by simp)
  have t1 := m ∅ 1 empty_disj (by simp)
  have t2 := m ∅ 2 empty_disj (by simp)
  have t3 := m ∅ 3 empty_disj (by simp)
  have x0 := m {x} 0 x_disj (by simp)
  have x1 := m {x} 1 x_disj (by simp)
  have x2 := m {x} 2 x_disj (by simp)
  have y0 := m {y} 0 y_disj (by simp)
  have y1 := m {y} 1 y_disj (by simp)
  have y2 := m {y} 2 y_disj (by simp)
  have j0 := m {x,y} 0 xy_disj (by simp [hxy])
  have j1 := m {x,y} 1 xy_disj (by simp [hxy])
  norm_num [hk, hxy, h6t, h6x, h6y, h6j, multiplicity, Nat.choose] at t0 t1 t2 t3 x0 x1 x2 y0 y1 y2 j0 j1
  have te : through F ∅ = F := by simp [through]
  rw [te] at t0 t1 t2 t3
  obtain ⟨u00,u01,u02⟩ := hist_ineq F K x y 0
  obtain ⟨u10,u11,u12⟩ := hist_ineq F K x y 1
  obtain ⟨u20,u21,u22⟩ := hist_ineq F K x y 2
  obtain ⟨u30,u31,u32⟩ := hist_ineq F K x y 3
  obtain ⟨u40,u41,u42⟩ := hist_ineq F K x y 4
  let k := hist F K 4
  let a := hist (through F {x}) K 0
  let b := hist (through F {x}) K 4
  let c := hist (through F {y}) K 0
  let d := hist (through F {y}) K 4
  let j := hist (through F {x,y}) K
  have hk4 : k ≤ 4 := by dsimp only [k]; clear * - t0 t1 t2 t3; omega
  have total0 : hist F K 0 = k := by dsimp only [k]; clear * - t0 t1 t2 t3; omega
  have total1 : hist F K 1 + 4*k = 18 := by dsimp only [k]; clear * - t1 t2 t3; omega
  have total2 : hist F K 2 = 6*k := by dsimp only [k]; clear * - t2 t3; omega
  have total3 : hist F K 3 + 4*k = 60 := by dsimp only [k]; clear * - t3; omega
  have xone : hist (through F {x}) K 1 + 3*a + b = 6 := by
    dsimp only [a,b]; clear * - x0 x1 x2; omega
  have yone : hist (through F {y}) K 1 + 3*c + d = 6 := by
    dsimp only [c,d]; clear * - y0 y1 y2; omega
  have xtwo : hist (through F {x}) K 2 = 12 + 3*a + 3*b := by
    dsimp only [a,b]; clear * - x0 x1 x2; omega
  have ytwo : hist (through F {y}) K 2 = 12 + 3*c + 3*d := by
    dsimp only [c,d]; clear * - y0 y1 y2; omega
  have xthree : hist (through F {x}) K 3 + a + 3*b = 16 := by
    dsimp only [a,b]; clear * - x0 x1 x2; omega
  have ythree : hist (through F {y}) K 3 + c + 3*d = 16 := by
    dsimp only [c,d]; clear * - y0 y1 y2; omega
  have jointSum : 3*j 0 + 2*j 1 + j 2 = 12 + j 4 := by
    dsimp only [j]; clear * - j0 j1; omega
  have momentSum : j 0 + j 1 + j 2 + j 3 + j 4 = 14 := j0
  have jointOne : 4*k + 2*(b+d) ≤ j 1 + 6 + 3*(a+b+c+d) := by
    change _ ≤ hist F K 1 + j 1 at u12
    clear * - xone yone total1 u12
    omega
  have jointTwo : 24 + 3*(a+b+c+d) ≤ 6*k + j 2 := by
    change _ ≤ hist F K 2 + j 2 at u22
    clear * - xtwo ytwo total2 u22
    omega
  have minJoint : 18 + 2*(b+d) ≤ 2*k + j 1 + j 2 := by
    clear * - jointOne jointTwo
    omega
  have jointFourBound : 2*j 4 ≤ b+d := by
    change j 4 ≤ b at u40
    change j 4 ≤ d at u41
    clear * - u40 u41
    omega
  have xcap (i : ℕ) : hist (through F {x}) K i ≤ hist F K i := by
    exact card_le_card (fun _ he => ⟨(mem_filter.mp (mem_filter.mp he).1).1,
      (mem_filter.mp he).2⟩ |> mem_filter.mpr)
  have ycap (i : ℕ) : hist (through F {y}) K i ≤ hist F K i := by
    exact card_le_card (fun _ he => ⟨(mem_filter.mp (mem_filter.mp he).1).1,
      (mem_filter.mp he).2⟩ |> mem_filter.mpr)
  have lowerK : 3 ≤ k := by
    have hxcap := xcap 2
    clear * - hxcap xtwo total2 jointOne jointSum jointTwo jointFourBound
    omega
  have profileData :
      j 0 = 0 ∧ j 1 = 0 ∧ j 2 = 12 ∧ j 4 = 0 ∧
      ((k = 3 ∧ b = 0 ∧ d = 0 ∧ a+c = 2) ∨
       (k = 4 ∧ b+d = 1 ∧ a+c = 3) ∨
       (k = 4 ∧ b = 0 ∧ d = 0 ∧ a = 2 ∧ c = 2)) := by
    have branch : k = 3 ∨ k = 4 := by clear * - lowerK hk4; omega
    rcases branch with e | e
    · clear * - e jointSum jointOne jointTwo minJoint jointFourBound
      omega
    · have boundB : b+d ≤ 1 := by
        clear * - e jointSum minJoint jointFourBound
        omega
      by_cases h : b+d = 0
      · have xx := xcap 1
        have yy := ycap 1
        clear * - e h jointSum jointTwo jointFourBound xone yone xx yy total1
        omega
      · clear * - e h boundB jointSum jointOne jointTwo minJoint jointFourBound
        omega
  rcases profileData with ⟨jj0,jj1,jj2,jj4,cc⟩
  have jj3 : j 3 = 2 := by clear * - momentSum jj0 jj1 jj2 jj4; omega
  have htotal : histogram F K ∅ =
      (hist F K 0, hist F K 1, hist F K 2, hist F K 3, k) := by
    simp only [histogram, count_eq, te, k]
  have hleft : histogram F K {x} =
      (a, hist (through F {x}) K 1, hist (through F {x}) K 2, hist (through F {x}) K 3, b) := by
    simp only [histogram, count_eq, a, b]
  have hright : histogram F K {y} =
      (c, hist (through F {y}) K 1, hist (through F {y}) K 2, hist (through F {y}) K 3, d) := by
    simp only [histogram, count_eq, c, d]
  refine ⟨?_, ?_⟩
  · simp only [histogram, count_eq]
    change (j 0, j 1, j 2, j 3, j 4) = _
    rw [jj0, jj1, jj2, jj3, jj4]
  dsimp only
  rw [htotal, hleft, hright]
  exact classify_rows k a b c d _ _ _ _ _ _ _ _ _ _
    total0 total1 total2 total3 xone xtwo xthree yone ytwo ythree cc

end Design16.FourthOrder.SixProfiles
