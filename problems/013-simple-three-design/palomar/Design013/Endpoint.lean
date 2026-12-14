module

public import Design013.SaturatedFive
public import Design013.SixMatching

@[expose] public section

open Finset
namespace Design16.FourthOrder

private def through (F : Finset Points) (R : Points) := F.filter (R ⊆ ·)
private def hist (F : Finset Points) (K : Points) (i : ℕ) :=
  (F.filter (fun B => (K ∩ B).card = i)).card

private theorem moment (F : Finset Points) (K R : Points) (j : ℕ)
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

set_option maxHeartbeats 1000000 in
theorem endpoint_overlap_at_most_three (F : Finset Points) (K D : Points) (x y : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hx : x ∉ K) (hy : y ∉ K) (hxy : x ≠ y)
    (ha : insert x K ∈ F) (hb : insert y K ∈ F)
    (hD : D ∈ F) (dx : x ∈ D) (dy : y ∈ D) : (K ∩ D).card ≤ 3 := by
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
        have eq : K ∩ E = K := eq_of_subset_of_card_le inter_subset_left (by omega)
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
  let v := hist (through F {x,y}) K 1
  let w := hist (through F {x,y}) K 4
  have hk4 : k ≤ 4 := by dsimp only [k]; clear * - t0 t1 t2 t3; omega
  have hxone : hist (through F {x}) K 1 + 3*a + b = 6 := by dsimp only [a,b]; clear * - x0 x1 x2; omega
  have hyone : hist (through F {y}) K 1 + 3*c + d = 6 := by dsimp only [c,d]; clear * - y0 y1 y2; omega
  have htone : hist F K 1 + 4*k = 18 := by dsimp only [k]; clear * - t0 t1 t2 t3; omega
  have ht2 : hist F K 2 = 6*k := by dsimp only [k]; clear * - t0 t1 t2 t3; omega
  have hx2 : hist (through F {x}) K 2 = 12 + 3*a + 3*b := by dsimp only [a,b]; clear * - x0 x1 x2; omega
  have hy2 : hist (through F {y}) K 2 = 12 + 3*c + 3*d := by dsimp only [c,d]; clear * - y0 y1 y2; omega
  have hj2 : hist (through F {x,y}) K 2 + 2*v ≤ 12 + w := by dsimp only [v,w]; clear * - j0 j1; omega
  have xcap : hist (through F {x}) K 1 ≤ hist F K 1 := by
    exact card_le_card (fun E he => ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩ |> mem_filter.mpr)
  have ycap : hist (through F {y}) K 1 ≤ hist F K 1 := by
    exact card_le_card (fun E he => ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩ |> mem_filter.mpr)
  have jt : hist (through F {x,y}) K 4 = 0 := by
    change w = 0
    by_contra hw
    have wb : w ≤ b := u40
    have wd : w ≤ d := u41
    have m2 : 12 + 3*a + 3*b + 3*c + 3*d + 2*v ≤ 6*k + w := by clear * - hx2 hy2 hj2 ht2 u22; omega
    have m1 : 4*k ≤ 6 + 3*a + b + 3*c + d + v := by
      change hist (through F {x}) K 1 + hist (through F {y}) K 1 ≤ hist F K 1 + v at u12
      clear * - hxone hyone htone u12
      omega
    have k3 : 3 ≤ k := by clear * - hw wb wd m2; omega
    have branch : k = 3 ∨ k = 4 := by clear * - k3 hk4; omega
    rcases branch with e | e
    · clear * - e m1 m2 wb wd hw
      omega
    · have ha1 : 4 ≤ 3*a + b := by clear * - hxone htone xcap e; omega
      have hc1 : 4 ≤ 3*c + d := by clear * - hyone htone ycap e; omega
      have bp : b + d = 2 := by clear * - e m2 ha1 hc1 wb wd hw; omega
      clear * - e bp m1 m2 ha1 hc1 wb wd hw
      omega
  have hdj : D ∈ through F {x,y} :=
    mem_filter.mpr ⟨hD, insert_subset_iff.mpr ⟨dx, singleton_subset_iff.mpr dy⟩⟩
  have hh6 : ¬ (K ∩ D).card = 6 := by
    have hh : (through F {x,y}).filter (fun E => (K ∩ E).card = 6) = ∅ :=
      card_eq_zero.mp h6j
    intro e
    have hm : D ∈ (through F {x,y}).filter (fun E => (K ∩ E).card = 6) := mem_filter.mpr ⟨hdj, e⟩
    exact notMem_empty D (hh ▸ hm)
  have hh4 : ¬ (K ∩ D).card = 4 := by
    have hh : (through F {x,y}).filter (fun E => (K ∩ E).card = 4) = ∅ :=
      card_eq_zero.mp jt
    intro e
    have hm : D ∈ (through F {x,y}).filter (fun E => (K ∩ E).card = 4) := mem_filter.mpr ⟨hdj, e⟩
    exact notMem_empty D (hh ▸ hm)
  have hm := bnd D hD
  have hd := av D hD
  clear * - hm hd hh4 hh6
  omega

/-- Three heptads with pair overlap counts 6,5,5 cannot share exactly four points. -/
theorem forbidden_three_heptads (F : Finset Points) (A B D : Points)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (ha : A ∈ F) (hb : B ∈ F) (hd : D ∈ F)
    (six : (A ∩ B).card = 6) (ad : (A ∩ D).card = 5) (bd : (B ∩ D).card = 5) :
    ((A ∩ B) ∩ D).card ≠ 4 := by
  classical
  let K := A ∩ B
  have hk : K.card = 6 := six
  have split (G : Points) (inc : K ⊆ G) (hg : G ∈ F) :
      ∃ x, x ∉ K ∧ insert x K = G := by
    have one : (G \ K).card = 1 := by rw [card_sdiff_of_subset inc, sz G hg, hk]
    obtain ⟨x, eq⟩ := card_eq_one.mp one
    have hmem : x ∈ G \ K := by rw [eq]; exact mem_singleton_self x
    refine ⟨x, (mem_sdiff.mp hmem).2, ?_⟩
    simpa only [eq, singleton_union] using sdiff_union_of_subset inc
  obtain ⟨x,hx,ax⟩ := split A inter_subset_left ha
  obtain ⟨y,hy,byy⟩ := split B inter_subset_right hb
  have xy : x ≠ y := by
    rintro rfl
    have eq : A = B := ax.symm.trans byy
    rw [eq, inter_self, sz B hb] at six
    contradiction
  intro four
  have hit (z : Fin 16) (five : ((insert z K) ∩ D).card = 5) : z ∈ D := by
    by_contra no
    rw [insert_inter_of_notMem no] at five
    change (K ∩ D).card = 4 at four
    omega
  have xd := hit x (ax ▸ ad)
  have yd := hit y (byy ▸ bd)
  have bound := endpoint_overlap_at_most_three F K D x y sz bal hk hx hy xy
    (ax ▸ ha) (byy ▸ hb) hd xd yd
  change (K ∩ D).card = 4 at four
  omega

end Design16.FourthOrder
