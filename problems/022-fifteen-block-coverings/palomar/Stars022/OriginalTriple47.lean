module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import Stars022.Inverse15
public import Stars022.Lines15

@[expose] public section

-- Round15.lean
section
namespace Stars15.Inverse

def target (k : ℕ) : ℕ :=
  max (3*k + 9*(5*k/24)/5) (4*k - 3*(5*k/24+1))

theorem target_step (k : ℕ) (hk : 27 ≤ k) : target (k+24) = target k + 81 := by
  have q : 5*(k+24)/24 = 5*k/24 + 5 := by omega
  have r : 9*(5*(k+24)/24)/5 = 9*(5*k/24)/5 + 9 := by rw [q]; omega
  unfold target
  rw [r,q]
  omega

theorem rank_to_target (k v : ℕ) (limit : v ≤ 4*k)
    (rank : 5*v ≤ 15*k+9*((4*k-v)/3)) : v ≤ target k := by
  unfold target
  omega

/- Parameterization shared by the physical constructions.
The first three parallel labels get one special group of d-3r ordinary
copies. The next three absorb r extra incidences each. -/
structure Counts where
  x : ℕ
  d : ℕ
  r : ℕ
  m : ℕ
  u : ℕ
  w : ℕ

def choice (k : ℕ) : Counts :=
  let x := (4*k-target k)/3
  let r := (4*k-target k)%3
  let d := k-3*x
  let m := 3*d+2*r-k
  let b := d-r-m
  ⟨x,d,r,m,b/2,b-b/2⟩

def Good (p : Counts) (k : ℕ) :=
  3*p.x+p.d = k ∧
  3*p.r ≤ p.d ∧
  p.m+p.u+p.w+p.r = p.d ∧
  p.u+p.w+2*p.d+3*p.r ≤ k ∧
  (p.d-3*p.r)+p.m+p.w+p.d ≤ k ∧
  (p.d-3*p.r)+p.m+p.u+p.d ≤ k ∧
  9*p.x+(p.d-3*p.r)+p.m+p.u+p.w+2*p.d+3*p.r = target k

def bump (p : Counts) : Counts := ⟨p.x+5,p.d+9,p.r,p.m+3,p.u+3,p.w+3⟩

theorem bump_ok {k : ℕ} (hk : 27 ≤ k) (p : Counts) (g : Good p k) :
    Good (bump p) (k+24) := by
  unfold Good at g ⊢
  rw [target_step k hk]
  dsimp [bump]
  omega

def Den (k : ℕ) := 27*k ≤ 8*target k+13 ∧ 3*k ≤ target k ∧ target k ≤ 4*k

set_option maxHeartbeats 1000000 in
private theorem ground : ∀ i : Fin 24, Good (choice (27+i.val)) (27+i.val) ∧ Den (27+i.val) := by
  unfold Good Den
  decide +kernel

theorem target_spec (k : ℕ) (hk : 27 ≤ k) : (∃ p, Good p k) ∧ Den k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases small : k < 51
    · obtain ⟨a,b⟩ := ground ⟨k-27, by omega⟩
      simp only [show 27 + (k-27) = k by omega] at a b
      exact ⟨⟨_,a⟩,b⟩
    have hprev : 27 ≤ k-24 := by omega
    obtain ⟨⟨p,g⟩,d⟩ := ih (k-24) (by omega) hprev
    have eq : k-24+24 = k := by omega
    have next := bump_ok hprev p g
    have step := target_step (k-24) hprev
    rw [eq] at next step
    refine ⟨⟨_,next⟩,?_⟩
    unfold Den at d ⊢
    omega

end Stars15.Inverse
end

-- Build15.lean
section
open Finset
namespace Stars15.Inverse

/- Lines 0..2, 3..5, 6..8 and 9..11 form the four classes.
The last three groups use a full first class, a single second-class
line and site 12. They work because every ordinary quint omitting
12 uses the first or second class. -/
private def seed : Fin 18 → List ℕ := ![
  [0,3,6,9],[0,4,7,11],[0,5,8,10],
  [1,3,7,10],[1,4,8,9],[1,5,6,11],
  [2,3,8,11],[2,4,6,10],[2,5,7,9],
  [0,1,2,13,14],[3,4,5,13,14],[3,4,5,12,14],[3,4,5,12,13],
  [6,7,8,12,14],[9,10,11,12,13],
  [0,1,2,3,12],[0,1,2,4,12],[0,1,2,5,12]]

private def copies (p : Counts) : Fin 18 → ℕ := ![
  p.x,p.x,p.x,p.x,p.x,p.x,p.x,p.x,p.x,
  p.d-3*p.r,p.m,p.u,p.w,p.d,p.d,p.r,p.r,p.r]

set_option maxHeartbeats 2000000 in
private theorem seed_meet : ∀ j l : Fin 18, ∃ i : Fin 15,
    i.val ∈ seed j ∧ i.val ∈ seed l := by decide +kernel

private theorem seed_size {k : ℕ} (p : Counts) (g : Good p k) :
    ∑ j, copies p j = target k := by
  simp [Fin.sum_univ_succ,copies]
  unfold Good at g
  omega

set_option maxHeartbeats 4000000 in
private theorem seed_load {k : ℕ} (p : Counts) (g : Good p k) (i : Fin 15) :
    (∑ j ∈ univ.filter (fun j => i.val ∈ seed j), copies p j) ≤ k := by
  unfold Good at g
  rw [sum_filter]
  simp only [Fin.sum_univ_succ]
  fin_cases i <;> norm_num [seed,copies] <;> omega

theorem build (k : ℕ) (hk : 27 ≤ k) :
    ∃ B : Fin 15 → Finset (Fin (target k)), (∀ i, (B i).card ≤ k) ∧
      (∀ x y : Fin (target k), x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) := by
  obtain ⟨⟨p,g⟩,_⟩ := target_spec k hk
  let v := target k
  let X := Σ j : Fin 18, Fin (copies p j)
  have card : Fintype.card X = v := by
    simp only [X, Fintype.card_sigma, Fintype.card_fin, seed_size p g, v]
  let e : X ≃ Fin v := Fintype.equivFinOfCardEq card
  let part (i : Fin 15) := (univ.filter fun j => i.val ∈ seed j).sigma
    (fun j => (univ : Finset (Fin (copies p j))))
  let B (i : Fin 15) := (part i).map e.toEmbedding
  refine ⟨B, ?_, ?_⟩
  · intro i
    unfold B part
    rw [Finset.card_map, Finset.card_sigma]
    simp only [card_univ,Fintype.card_fin]
    exact seed_load p g i
  · intro x y _
    obtain ⟨i, hx, hy⟩ := seed_meet (e.symm x).1 (e.symm y).1
    refine ⟨i, mem_map.mpr ⟨e.symm x, ?_, e.apply_symm_apply x⟩,
      mem_map.mpr ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, mem_univ _⟩
    · exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩, mem_univ _⟩


end Stars15.Inverse
end

-- Rank15.lean
section
open Finset
namespace Stars15.Inverse

/-- A rank-four type contributes its multiplicity three extra times to its
    four sites. Round the individual bound before summing over those types. -/
theorem rank_round (s : Family) (w : Edge → ℕ) (k : ℕ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (cap : ∀ x : Site, (∑ p ∈ s with x ∈ p, w p) ≤ k)
    (few : (s.filter (fun p => p.card = 4)).card ≤ 9)
    (big : 3*k < ∑ p ∈ s, w p) :
    5*(∑ p ∈ s, w p) ≤ 15*k+9*((4*k-(∑ p ∈ s, w p))/3) := by
  have incidence (p : Edge) :
      (∑ q ∈ s, (p ∩ q).card * w q) ≤ p.card * k := by
    have bound := sum_le_sum (s := p) (fun x _ => cap x)
    simp only [sum_filter] at bound
    rw [sum_comm, sum_const, smul_eq_mul] at bound
    refine le_trans (le_of_eq (sum_congr rfl ?_)) bound
    intro q _
    rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul]
  have meeting (p : Edge) (hp : p ∈ s) (q : Edge) (hq : q ∈ s) :
      w q ≤ (p ∩ q).card * w q :=
    Nat.le_mul_of_pos_left _ (card_pos.mpr (hi p hp q hq))
  have rank (p : Edge) (hp : p ∈ s) : 4 ≤ p.card := by
    by_contra! small
    exact big.not_ge ((sum_le_sum (meeting p hp)).trans
      ((incidence p).trans (Nat.mul_le_mul_right k (show p.card ≤ 3 by omega))))
  let m := (4*k-(∑ p ∈ s, w p))/3
  have four (p : Edge) (hp : p ∈ s) (hr : p.card = 4) : w p ≤ m := by
    have term (q : Edge) (hq : q ∈ s) :
        w q + (if p = q then 3*w p else 0) ≤ (p ∩ q).card * w q := by
      by_cases he : p = q
      · subst q
        simp only [inter_self, hr, ite_true]
        omega
      · simpa [he] using meeting p hp q hq
    have bound := (sum_le_sum term).trans (incidence p)
    rw [sum_add_distrib, hr] at bound
    simp only [sum_ite_eq, ite_eq_left hp] at bound
    unfold m
    omega
  have pointwise (p : Edge) (hp : p ∈ s) :
      5*w p ≤ p.card*w p + (if p.card = 4 then m else 0) := by
    by_cases hr : p.card = 4
    · rw [ite_eq_left hr, hr]
      have := four p hp hr
      omega
    · rw [ite_eq_right hr, add_zero]
      exact Nat.mul_le_mul_right _ (by have := rank p hp; omega)
  have total := incidence univ
  simp only [univ_inter, card_univ, Fintype.card_fin, Site] at total
  have bound := sum_le_sum pointwise
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at bound
  exact bound.trans (Nat.add_le_add total (Nat.mul_le_mul_right m few))

end Stars15.Inverse
end

-- Result15.lean
section
open Finset
namespace Stars15.Inverse

theorem sparse : SparseCeiling := Model.sparse_le_nine

theorem rigidity : Rigidity := restore sparse

theorem fractional (s : Family) (w : Edge → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (hw : ∀ p ∈ s, 0 ≤ w p) (hc : ∀ x, (∑ p ∈ s with x ∈ p, w p) ≤ 1) :
    ∑ p ∈ s, w p ≤ 27/8 := by
  have b := ceiling sparse s (fun p => 24*w p) hi
    (fun p hp => mul_nonneg (by norm_num) (hw p hp)) (by
      intro x
      rw [← mul_sum]
      linarith [hc x])
  rw [← mul_sum] at b
  linarith

theorem divisible (v k : ℕ) (hv : 2 ≤ v) (hk : 0 < k) (hr : 8*v = 27*k) :
    (∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
       (∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)) ↔ 24 ∣ k :=
  exact_ratio sparse v k hv hk hr

theorem physical (v k : ℕ) (hv : 2 ≤ v)
    (B : Fin 15 → Finset (Fin v)) (cap : ∀ i, (B i).card ≤ k)
    (cover : ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) :
    ∃ (A : Family) (n : Edge → ℕ), (∀ p ∈ A, ∀ q ∈ A, (p ∩ q).Nonempty) ∧
      (∀ i : Site, (∑ p ∈ A with i ∈ p, n p) ≤ k) ∧ (∑ p ∈ A, n p) = v := by
  let P (x : Fin v) : Edge := univ.filter fun i => x ∈ B i
  let A := univ.image P
  let n (p : Edge) := (univ.filter fun x => P x = p).card
  have support (x : Fin v) : P x ∈ A := mem_image_of_mem P (mem_univ x)
  have common (x y : Fin v) : ∃ i, x ∈ B i ∧ y ∈ B i := by
    by_cases he : x = y
    · subst y
      let z : Fin v := ⟨if x.val = 0 then 1 else 0, by split <;> omega⟩
      have hxz : x ≠ z := by
        intro e
        have := congrArg Fin.val e
        dsimp [z] at this
        split at this <;> omega
      obtain ⟨i, hi, _⟩ := cover x z hxz
      exact ⟨i, hi, hi⟩
    · exact cover x y he
  have meet : ∀ p ∈ A, ∀ q ∈ A, (p ∩ q).Nonempty := by
    intro p hp q hq
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    obtain ⟨y, _, rfl⟩ := mem_image.mp hq
    obtain ⟨i, hx, hy⟩ := common x y
    exact ⟨i, mem_inter.mpr ⟨by simp [P, hx], by simp [P, hy]⟩⟩
  have count (T : Family) :
      (∑ p ∈ T, n p) = (univ.filter fun x => P x ∈ T).card :=
    sum_card_fiberwise_eq_card_filter univ T P
  refine ⟨A,n,meet,?_,?_⟩
  · intro i
    have same : (univ.filter fun x => P x ∈ star A i) = B i := by
      ext x
      simp only [star, mem_filter, mem_univ, support, true_and]
      simp [P]
    change (∑ p ∈ star A i, n p) ≤ k
    rw [count,same]
    exact cap i
  · rw [count]
    simp [support]

theorem maximum (k v : ℕ) (hv : 2 ≤ v) (hk : 0 < k)
    (B : Fin 15 → Finset (Fin v)) (cap : ∀ i, (B i).card ≤ k)
    (cover : ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) :
    8*v ≤ 27*k := by
  obtain ⟨A,n,hi,hc,mass⟩ := physical v k hv B cap cover
  have kk : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := fractional A (fun p => (n p : ℝ)/k) hi
    (by intros; positivity) (by
      intro x
      rw [← sum_div,← Nat.cast_sum,div_le_iff₀ kk,one_mul]
      exact_mod_cast hc x)
  rw [← sum_div,← Nat.cast_sum,mass,div_le_iff₀ kk] at h
  have : 8*(v : ℝ) ≤ 27*k := by linarith
  exact_mod_cast this


end Stars15.Inverse
end

-- Transfer47.lean
section
open Finset
namespace Stars15.Envelope
open Stars15.Inverse

/- Adapted from Mills018.Completion.Tight27. The objective counts original types on fifteen labels. -/
private def Intersecting (s : Family) := ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty
private noncomputable def spot (s : Family) (w : Edge → ℝ) (x : Site) :=
  ∑ p ∈ s, if x ∈ p then w p else 0

/- The elimination step follows L14.Sparse. The objective counts original
patterns only. Artificial singleton columns fill unused block capacity. -/
private theorem sum_star (s : Finset Edge) (w : Edge → ℝ) (i : Fin 15) :
    spot s w i = ∑ p ∈ s.filter (fun p => i ∈ p), w p := by
  simp only [spot, sum_filter]

private theorem direction (credit : Finset Edge) (s : Finset Edge) (hlarge : 15 < s.card) :
    ∃ d : Edge → ℝ, (∃ p ∈ s, d p ≠ 0) ∧ (∀ i, spot s d i = 0) ∧
      (∑ p ∈ s.filter (· ∈ credit), d p) ≤ 0 := by
  classical
  let incidence (p : Edge) (i : Fin 15) : ℝ := if i ∈ p then 1 else 0
  have dependent : ¬ LinearIndepOn ℝ incidence (s : Set Edge) := by
    intro independent
    change LinearIndependent ℝ (fun p : s => incidence p) at independent
    exact (not_le_of_gt hlarge) (by simpa [Module.finrank_pi] using
      independent.fintype_card_le_finrank)
  rw [linearIndepOn_finset_iff] at dependent
  push Not at dependent
  obtain ⟨d, hzero, p, hp, hdp⟩ := dependent
  have hload (i : Fin 15) : spot s d i = 0 := by
    have hcoord := congrFun hzero i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, incidence,
      mul_ite, mul_one, mul_zero, Pi.zero_apply, spot] using hcoord
  by_cases hsum : (∑ p ∈ s.filter (· ∈ credit), d p) ≤ 0
  · exact ⟨d, ⟨p, hp, hdp⟩, hload, hsum⟩
  · refine ⟨fun p => -d p, ⟨p, hp, neg_ne_zero.mpr hdp⟩, ?_, ?_⟩
    · intro i
      rw [sum_star, sum_neg_distrib, ← sum_star s d i, hload i, neg_zero]
    · rw [sum_neg_distrib]
      exact neg_nonpos.mpr (le_of_lt (lt_of_not_ge hsum))

/-- Shrink a positive support to at most fifteen members without losing credited mass or changing loads. -/
private theorem reduce_scored (credit : Finset Edge) (s : Finset Edge) (w : Edge → ℝ)
    (hn : ∀ p ∈ s, p.Nonempty) (hw : ∀ p ∈ s, 0 < w p) :
    ∃ (t : Finset Edge) (v : Edge → ℝ), t ⊆ s ∧ t.card ≤ 15 ∧
      (∀ p ∈ t, 0 < v p) ∧ (∑ p ∈ s.filter (· ∈ credit), w p) ≤ (∑ p ∈ t.filter (· ∈ credit), v p) ∧
      ∀ i, spot t v i = spot s w i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with | _ s ih
  by_cases hs : s.card ≤ 15
  · exact ⟨s, w, Subset.rfl, hs, hw, le_rfl, fun _ => rfl⟩
  obtain ⟨d, hd, hdload, hdsum⟩ := direction credit s (lt_of_not_ge hs)
  let decreasing := s.filter (fun p => 0 < d p)
  have hdecreasing : decreasing.Nonempty := by
    by_contra h
    obtain ⟨p, hp, hdp⟩ := hd
    obtain ⟨i, hi⟩ := hn p hp
    have nonpos (q : Edge) (hq : q ∈ s) : d q ≤ 0 := by
      apply le_of_not_gt
      intro hdq
      exact h ⟨q, mem_filter.mpr ⟨hq, hdq⟩⟩
    have negative : spot s d i < 0 := calc
      _ < ∑ q ∈ s, (0 : ℝ) := by
        apply sum_lt_sum
        · intro q hq
          by_cases hqi : i ∈ q
          · simp [hqi, nonpos q hq]
          · simp [hqi]
        · exact ⟨p, hp, by simpa [hi] using lt_of_le_of_ne (nonpos p hp) hdp⟩
      _ = 0 := by simp
    exact (ne_of_lt negative) (hdload i)
  obtain ⟨p, hp, smallest⟩ := exists_min_image decreasing (fun q => w q / d q) hdecreasing
  obtain ⟨hps, hpd⟩ := mem_filter.mp hp
  let step := w p / d p
  have hstep : 0 < step := div_pos (hw p hps) hpd
  let v (q : Edge) := w q - step * d q
  have hv (q : Edge) (hq : q ∈ s) : 0 ≤ v q := by
    apply sub_nonneg.mpr
    by_cases hqd : 0 < d q
    · exact (le_div_iff₀ hqd).mp (smallest q (mem_filter.mpr ⟨hq, hqd⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hstep.le (le_of_not_gt hqd)).trans (hw q hq).le
  have hvp : v p = 0 := by
    simp [v, step, div_mul_cancel₀ _ (ne_of_gt hpd)]
  let t := s.filter (fun q => 0 < v q)
  have ht : t ⊂ s := (ssubset_iff_of_subset (filter_subset _ _)).2
    ⟨p, hps, by simp [hvp]⟩
  have eraseZeros (f : Edge → ℝ) (hf : ∀ q ∈ s, v q = 0 → f q = 0) :
      (∑ q ∈ t, f q) = ∑ q ∈ s, f q := by
    apply sum_subset (filter_subset _ _)
    intro q hq hqt
    have hnonpos : v q ≤ 0 := le_of_not_gt fun hpos => hqt (mem_filter.mpr ⟨hq, hpos⟩)
    exact hf q hq (le_antisymm hnonpos (hv q hq))
  have mass : (∑ q ∈ s.filter (· ∈ credit), w q) ≤ ∑ q ∈ t.filter (· ∈ credit), v q := by
    have same : (∑ q ∈ t.filter (· ∈ credit), v q) = ∑ q ∈ s.filter (· ∈ credit), v q := by
      conv_lhs => rw [sum_filter]
      conv_rhs => rw [sum_filter]
      exact eraseZeros (fun q => if q ∈ credit then v q else 0) (fun q _ h => by simp [h])
    rw [same]
    simp only [v, sum_sub_distrib, ← mul_sum]
    linarith [mul_nonpos_of_nonneg_of_nonpos hstep.le hdsum]
  have loads (i : Fin 15) : spot t v i = spot s w i := calc
    _ = spot s v i := eraseZeros _ (fun q _ hq => by simp [hq])
    _ = _ := by
      simp only [sum_star, v, sum_sub_distrib, ← mul_sum]
      rw [← sum_star s d i, hdload i, mul_zero, sub_zero]
  obtain ⟨u, z, hus, hu, hz, hmass, hloads⟩ :=
    ih t ht v (fun q hq => hn q (ht.subset hq)) (fun q hq => (mem_filter.mp hq).2)
  exact ⟨u, z, hus.trans ht.subset, hu, hz, mass.trans hmass, fun i => (hloads i).trans (loads i)⟩


/-- A distribution can be replaced on a subset without losing mass.
If all fifteen places are used, every spot is tight. -/
private theorem tight_sparse {C : ℝ} (s : Finset Edge) (w : Edge → ℝ) (hi : Intersecting s)
    (hw : ∀ p ∈ s, 0 < w p) (hm : C < ∑ p ∈ s, w p) (hc : ∀ i, spot s w i ≤ C) :
    ∃ (t : Finset Edge) (v : Edge → ℝ), t ⊆ s ∧ t.card ≤ 15 ∧
      (∀ p ∈ t, 0 < v p) ∧ (∑ p ∈ s, w p) ≤ (∑ p ∈ t, v p) ∧
      (∀ i, spot t v i ≤ C) ∧ (t.card = 15 → ∀ i, spot t v i = C) := by
  classical
  have noSingle (i : Fin 15) : ({i} : Edge) ∉ s := by
    intro h
    have full : spot s w i = ∑ p ∈ s, w p := by
      apply sum_congr rfl
      intro p hp
      have on : i ∈ p := by
        obtain ⟨x,hx⟩ := hi {i} h p hp
        obtain ⟨he,hxp⟩ := mem_inter.mp hx
        exact mem_singleton.mp he ▸ hxp
      exact ite_eq_left on
    linarith [hc i]
  let extra : Finset Edge := univ.filter (fun p => ∃ i, p = {i} ∧ spot s w i < C)
  have mem {p} : p ∈ extra ↔ ∃ i, p = {i} ∧ spot s w i < C := by simp [extra]
  have dis : Disjoint s extra := by
    apply disjoint_left.mpr
    intro p hp he
    obtain ⟨i,rfl,_⟩ := mem.mp he
    exact noSingle i hp
  let u := s ∪ extra
  let a (p : Edge) := if p ∈ s then w p else ∑ i ∈ p, (C - spot s w i)
  have on (p) (hp : p ∈ s) : a p = w p := ite_eq_left hp
  have unit (i : Fin 15) : a {i} = C - spot s w i := by simp [a,noSingle]
  have pos (p) (hp : p ∈ u) : p.Nonempty ∧ 0 < a p := by
    rcases mem_union.mp hp with h | h
    · exact ⟨by simpa using hi p h p h, by rw [on p h]; exact hw p h⟩
    obtain ⟨i,rfl,h⟩ := mem.mp h
    exact ⟨singleton_nonempty i,by rw [unit]; linarith⟩
  have filled (i) : spot u a i = C := by
    have h : (∑ p ∈ s, if i ∈ p then a p else 0) = spot s w i := by
      apply sum_congr rfl
      intro p hp
      rw [on p hp]
    rw [spot,show u = s ∪ extra from rfl,sum_union dis,h]
    have other (p : Edge) (hp : p ∈ extra) (ne : p ≠ {i}) : (if i ∈ p then a p else 0) = 0 := by
      apply ite_eq_right
      obtain ⟨j,rfl,_⟩ := mem.mp hp
      intro hj
      exact ne (by rw [mem_singleton.mp hj])
    by_cases small : spot s w i < C
    · rw [sum_eq_single_of_mem {i} (mem.mpr ⟨i,rfl,small⟩) other, ite_eq_left (mem_singleton_self i),unit]
      ring
    have absent : ({i} : Edge) ∉ extra := by simpa [extra] using small
    rw [sum_eq_zero (fun p hp => other p hp (fun eq => absent (eq ▸ hp)))]
    linarith [hc i]
  obtain ⟨t,v,_,size,hv,more,same⟩ := reduce_scored s u a
    (fun p hp => (pos p hp).1) (fun p hp => (pos p hp).2)
  have old : u.filter (· ∈ s) = s := by ext p; simp [u]
  rw [old,sum_congr rfl on] at more
  let r := t.filter (· ∈ s)
  have sub : r ⊆ t := filter_subset _ _
  refine ⟨r,v,fun p hp => (mem_filter.mp hp).2,(card_le_card sub).trans size,
    fun p hp => hv p (sub hp),more,?_,?_⟩
  · intro i
    rw [← filled i,← same i]
    apply sum_le_sum_of_subset_of_nonneg sub
    intro p hp _
    split_ifs <;> first | exact le_rfl | exact (hv p hp).le
  · intro h i
    rw [eq_of_subset_of_card_le sub (size.trans h.ge),same i,filled i]



def Nine (s : Family) : Prop :=
  ∃ t : Family, t ⊆ s ∧ t.card = 9 ∧ (∀ p ∈ t, p.card = 4) ∧
    ∀ p ∈ t, ∀ q ∈ t, p ≠ q → (p ∩ q).card = 1

def OriginalRule : Prop :=
  ∀ (s : Family) (w : Edge → ℝ), (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) →
    (∀ p ∈ s, 0 < w p) → (∀ x : Site, load s w x ≤ 93/4) →
    78 ≤ ∑ p ∈ s, w p → Nine s → (s.filter fun p => p.card = 4).card ≤ 9

def SparseRule : Prop :=
  ∀ (s : Family) (w : Edge → ℝ), (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) →
    (∀ p ∈ s, 0 < w p) → (∀ x : Site, load s w x ≤ 93/4) →
    78 ≤ ∑ p ∈ s, w p → s.card ≤ 15 →
    (s.card = 15 → ∀ x : Site, load s w x = 93/4) → Nine s

theorem lift (raw : OriginalRule) (red : SparseRule)
    (s : Family) (w : Edge → ℝ) (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (pos : ∀ p ∈ s, 0 < w p) (cap : ∀ x : Site, load s w x ≤ 93/4)
    (mass : 78 ≤ ∑ p ∈ s, w p) : (s.filter fun p => p.card = 4).card ≤ 9 := by
  have eq (t : Family) (a : Edge → ℝ) (x : Site) : load t a x = spot t a x := by
    simp only [load,star,spot,sum_filter]
  obtain ⟨t,v,sub,size,pv,more,hc,tight⟩ :=
    tight_sparse (C:=93/4) s w hi pos (by linarith) (fun i => (eq s w i).ge.trans (cap i))
  obtain ⟨u,us,c,d,lin⟩ := red t v (fun p hp q hq => hi p (sub hp) q (sub hq))
    pv (fun i => (eq t v i).le.trans (hc i)) (mass.trans more) size
    (fun h i => (eq t v i).trans (tight h i))
  exact raw s w hi pos cap mass ⟨u,us.trans sub,c,d,lin⟩

/-- One density estimate suffices for all capacities from 27 onward. -/
theorem threshold_ratio (k v : ℕ) (hk : 27 ≤ k) (beyond : target k < v) :
    104*k ≤ 31*v := by
  have close : 27*k ≤ 8*target k + 13 := by unfold target; omega
  by_cases late : 31 ≤ k
  · omega
  unfold target at beyond
  interval_cases k <;> norm_num at beyond ⊢ <;> omega

theorem maximum_if (raw : OriginalRule) (red : SparseRule) (k : ℕ) (hk : 27 ≤ k) :
    IsGreatest {v : ℕ | ∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} (target k) := by
  refine ⟨build k hk,?_⟩
  rintro v ⟨B,cap,cover⟩
  by_contra! small
  have kv := threshold_ratio k v hk small
  have hv : 2 ≤ v := by omega
  obtain ⟨A,n,hi,hc,mass⟩ := physical v k hv B cap cover
  let T := A.filter (fun p => 0 < n p)
  have sub : T ⊆ A := filter_subset _ _
  have same : ∑ p ∈ T, n p = v := by
    rw [← mass]
    apply sum_subset sub
    intro p hp out
    exact Nat.eq_zero_of_not_pos fun h => out (mem_filter.mpr ⟨hp,h⟩)
  have tc (x : Site) : ∑ p ∈ T with x ∈ p, n p ≤ k :=
    (sum_le_sum_of_subset (filter_subset_filter _ sub)).trans (hc x)
  have kk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let w (p : Edge) : ℝ := 93/4*(n p : ℝ)/k
  have wt (U : Family) : ∑ p ∈ U, w p = 93/4*((∑ p ∈ U, n p) : ℝ)/k := by
    simp only [w,← sum_div,← mul_sum,← Nat.cast_sum]
  have lo : 78 ≤ ∑ p ∈ T, w p := by
    rw [wt,← Nat.cast_sum,same,le_div_iff₀ kk]
    have a : 104*(k : ℝ) ≤ 31*v := by exact_mod_cast kv
    linarith
  have inter : ∀ p ∈ T, ∀ q ∈ T, (p ∩ q).Nonempty :=
    fun p hp q hq => hi p (sub hp) q (sub hq)
  have few := lift raw red T w inter (by
    intro p hp
    have hn : 0 < n p := (mem_filter.mp hp).2
    unfold w
    positivity) (by
    intro x
    rw [load,wt,div_le_iff₀ kk]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast tc x) (by norm_num)) lo
  have r := rank_round T n k inter tc few (by omega)
  rw [same] at r
  exact small.not_ge (rank_to_target k v (by omega) r)

end Stars15.Envelope
end

-- OriginalStar47.lean
section
open Finset
namespace Stars15.Envelope

/-- Rows are the nine chosen sets. These hypotheses say nothing about the
weights, the other sets, or tightness. -/
structure Rows (F : Family) : Prop where
  nine : F.card = 9
  four : ∀ p ∈ F, p.card = 4
  linear : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1

def active (F : Family) : Edge := univ.filter fun x => 0 < deg F x

/-- Count pairs of a row containing x and a member of B on that row. -/
theorem star_incidence (F : Family) (x : Site) (B : Edge) :
    (∑ p ∈ star F x, (B ∩ p).card) = ∑ y ∈ B, freq F x y :=
  Inverse.incidences_one _ _

theorem freq_self_row (F : Family) (x : Site) : freq F x x = deg F x := by
  have same : star (star F x) x = star F x := by ext; simp [star]
  unfold freq deg
  rw [same]

namespace Rows
variable {F : Family} (h : Rows F)
include h

theorem pair_le {x y : Site} (hne : y ≠ x) : freq F x y ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨px,py⟩ := mem_filter.mp hp
  obtain ⟨qx,qy⟩ := mem_filter.mp hq
  obtain ⟨pf,xp⟩ := mem_filter.mp px
  obtain ⟨qf,xq⟩ := mem_filter.mp qx
  by_contra ne
  exact hne (card_le_one.mp (h.linear p pf q qf ne).le
    y (mem_inter.mpr ⟨py,qy⟩) x (mem_inter.mpr ⟨xp,xq⟩))

theorem row_sum (p : Edge) (hp : p ∈ F) : ∑ x ∈ p, deg F x = 12 := by
  rw [← Inverse.incidences_one, ← add_sum_erase F _ hp, inter_self, h.four p hp]
  have one (q : Edge) (hq : q ∈ F.erase p) : (p ∩ q).card = 1 :=
    h.linear p hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm
  rw [sum_congr rfl one, sum_const, smul_eq_mul, card_erase_of_mem hp, h.nine]

theorem degree_cap (x : Site) : deg F x ≤ 4 := by
  have a := star_incidence F x univ
  have size (p : Edge) (hp : p ∈ star F x) : (univ ∩ p).card = 4 := by
    rw [univ_inter, h.four p (mem_filter.mp hp).1]
  rw [sum_congr rfl size, sum_const, smul_eq_mul, ← add_sum_erase univ _ (mem_univ x),
      freq_self_row] at a
  have b := sum_le_sum (s := univ.erase x) (fun y hy => h.pair_le (mem_erase.mp hy).1)
  rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at b
  change deg F x * 4 = _ at a
  omega

/-- A set hitting all nine rows pays for every row through an outside
label. Equality pairs that label with each member exactly once. -/
theorem outside {x : Site} {B : Edge} (hit : ∀ p ∈ F, (B ∩ p).Nonempty)
    (out : x ∉ B) :
    deg F x ≤ B.card ∧ (deg F x = B.card → ∀ y ∈ B, freq F x y = 1) := by
  have lo (p : Edge) (hp : p ∈ star F x) : 1 ≤ (B ∩ p).card :=
    card_pos.mpr (hit p (mem_filter.mp hp).1)
  have hi (y : Site) (hy : y ∈ B) : freq F x y ≤ 1 :=
    h.pair_le (fun eq => out (eq ▸ hy))
  have l := sum_le_sum lo
  rw [sum_const, smul_eq_mul, mul_one, star_incidence] at l
  change deg F x ≤ _ at l
  have u := sum_le_sum hi
  rw [sum_const, smul_eq_mul, mul_one] at u
  refine ⟨l.trans u, fun eq => (sum_eq_sum_iff_of_le hi).mp ?_⟩
  rw [sum_const, smul_eq_mul, mul_one]
  omega

theorem star_full {x : Site} (dx : deg F x = 4) {y : Site}
    (hy : y ∈ active F) (hne : y ≠ x) : freq F x y = 1 := by
  obtain ⟨p,hp⟩ := card_pos.mp (mem_filter.mp hy).2
  obtain ⟨pf,yp⟩ := mem_filter.mp hp
  by_cases xp : x ∈ p
  · exact le_antisymm (h.pair_le hne)
      (card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨pf,xp⟩,yp⟩⟩)
  have hit (q : Edge) (hq : q ∈ F) : (p ∩ q).Nonempty := by
    apply card_pos.mp
    by_cases ne : p = q
    · subst q; rw [inter_self,h.four p pf]; decide
    · rw [h.linear p pf q hq ne]; decide
  exact (h.outside hit xp).2 (dx.trans (h.four p pf).symm) y yp

theorem thirteen {x : Site} (dx : deg F x = 4) : (active F).card = 13 := by
  have hx : x ∈ active F := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have a := star_incidence F x (active F)
  have size (p : Edge) (hp : p ∈ star F x) : (active F ∩ p).card = 4 := by
    have sub : p ⊆ active F := fun y hy => mem_filter.mpr ⟨mem_univ _,
      card_pos.mpr ⟨p,mem_filter.mpr ⟨(mem_filter.mp hp).1,hy⟩⟩⟩
    rw [inter_eq_right.mpr sub, h.four p (mem_filter.mp hp).1]
  have eq (y : Site) (hy : y ∈ (active F).erase x) : freq F x y = 1 :=
    h.star_full dx (mem_erase.mp hy).2 (mem_erase.mp hy).1
  rw [sum_congr rfl size, sum_const, smul_eq_mul, ← add_sum_erase _ _ hx,
      freq_self_row, sum_congr rfl eq, sum_const, smul_eq_mul, card_erase_of_mem hx] at a
  change deg F x * 4 = _ at a
  omega

end Rows
end Stars15.Envelope
end

-- OriginalTriple47.lean
section
open Finset
namespace Stars15.Envelope

private theorem third {B : Edge} (size : B.card = 3) {x y : Site}
    (hx : x ∈ B) (hy : y ∈ B) (xy : x ≠ y) :
    ∃ z ∈ B, x ≠ z ∧ y ≠ z ∧ B = {x,y,z} := by
  have hye : y ∈ B.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((B.erase x).erase y).card by
    rw [card_erase_of_mem hye,card_erase_of_mem hx,size]; decide)
  obtain ⟨zy,ze⟩ := mem_erase.mp hz
  obtain ⟨zx,zb⟩ := mem_erase.mp ze
  refine ⟨z,zb,zx.symm,zy.symm,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · simp [size,xy,zx.symm,zy.symm]

namespace Rows
variable {F : Family} (h : Rows F)
include h

theorem forced {x : Site} (dx : deg F x = 4) {B : Edge} (size : B.card = 3)
    (hit : ∀ p ∈ F, (B ∩ p).Nonempty) : x ∈ B := by
  by_contra out
  have := (h.outside hit out).1
  omega

/-- If z in a hitting triple with x has degree at most three, then the third
label y has degree four. The triple uses exactly six incidences on x's four
rows and five more on the remaining rows, forcing a row through x,y,z. -/
theorem rigid {x y z : Site} (dx : deg F x = 4)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (small : deg F z ≤ 3)
    (hit : ∀ p ∈ F, (({x,y,z} : Edge) ∩ p).Nonempty) :
    deg F y = 4 ∧ deg F z = 3 ∧ ∃ p ∈ F, x ∈ p ∧ y ∈ p ∧ z ∈ p := by
  let B : Edge := {x,y,z}
  let m (p : Edge) := (B ∩ p).card
  have low (p : Edge) (hp : p ∈ F) : 1 ≤ m p := card_pos.mpr (hit p hp)
  have full : ∑ p ∈ F, m p = 4 + (deg F y + deg F z) := by
    unfold m B
    rw [Inverse.incidences_one]
    simp [xy,xz,yz,dx]
  have count := sum_le_sum low
  rw [sum_const, smul_eq_mul, h.nine, full] at count
  have bound := h.degree_cap y
  have activeY : y ∈ active F := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have activeZ : z ∈ active F := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have onX : ∑ p ∈ star F x, m p = 6 := by
    unfold m B
    rw [star_incidence]
    simp [xy,xz,yz,freq_self_row,dx,h.star_full dx activeY xy.symm,h.star_full dx activeZ xz.symm]
  have sub : star F x ⊆ F := filter_subset _ _
  have split : (∑ p ∈ F \ star F x, m p) + 6 = 4 + (deg F y + deg F z) := by
    rw [←onX, sum_sdiff sub, full]
  have one (p : Edge) (hp : p ∈ F \ star F x) : 1 ≤ m p :=
    low p (mem_sdiff.mp hp).1
  have lower := sum_le_sum one
  have nrest : ∑ _ ∈ F \ star F x, (1 : ℕ) = 5 := by
    rw [sum_const, smul_eq_mul, card_sdiff_of_subset sub, h.nine, show (star F x).card = 4 from dx]
  rw [nrest] at lower
  have dy : deg F y = 4 := by omega
  have dz : deg F z = 3 := by omega
  have exactOne : ∀ p ∈ F \ star F x, 1 = m p :=
    (sum_eq_sum_iff_of_le one).mp (by rw [nrest]; omega)
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < freq F y z by
    rw [h.star_full dy activeZ yz.symm]; decide)
  obtain ⟨yp,zp⟩ := mem_filter.mp hp
  obtain ⟨pf,py⟩ := mem_filter.mp yp
  refine ⟨dy,dz,p,pf,?_,py,zp⟩
  by_contra out
  have outside : p ∈ F \ star F x :=
    mem_sdiff.mpr ⟨pf, fun hx => out (mem_filter.mp hx).2⟩
  have le : (B ∩ p).card ≤ 1 := (exactOne p outside).ge
  exact yz (card_le_one.mp le y (mem_inter.mpr ⟨by simp [B],py⟩)
    z (mem_inter.mpr ⟨by simp [B],zp⟩))

/-- Two different hitting triples would force a row with degree sum 14. -/
theorem unique_triple {x : Site} (dx : deg F x = 4) {B C : Edge}
    (b : B.card = 3) (hb : ∀ p ∈ F, (B ∩ p).Nonempty)
    (c : C.card = 3) (hc : ∀ p ∈ F, (C ∩ p).Nonempty) : B = C := by
  have xb := h.forced dx b hb
  have xc := h.forced dx c hc
  by_contra ne
  have bad : ¬ B ⊆ C := fun sub => ne (eq_of_subset_of_card_le sub (by omega))
  obtain ⟨z,diff⟩ := sdiff_nonempty.mpr bad
  obtain ⟨zb,zc⟩ := mem_sdiff.mp diff
  have xz : x ≠ z := fun e => zc (e ▸ xc)
  obtain ⟨y,_,xy,zy,eb⟩ := third b xb zb xz
  have order : ({x,z,y} : Edge) = {x,y,z} := by ext; simp [or_comm]
  rw [order] at eb
  obtain ⟨dy,dz,p,pf,xp,yp,zp⟩ := h.rigid dx xy xz zy.symm
    ((h.outside hc zc).1.trans c.le) (eb ▸ hb)
  have yc := h.forced dy c hc
  obtain ⟨w,wc,xw,yw,ec⟩ := third c xc yc xy
  have zw : z ≠ w := fun e => zc (e.symm ▸ wc)
  have wb : w ∉ B := by simp [eb,xw.symm,yw.symm,zw.symm]
  obtain ⟨_,dw,q,qf,xq,yq,wq⟩ := h.rigid dx xy xw yw
    ((h.outside hb wb).1.trans b.le) (ec ▸ hc)
  have same : p = q := card_le_one.mp (h.pair_le xy.symm)
    p (mem_filter.mpr ⟨mem_filter.mpr ⟨pf,xp⟩,yp⟩)
    q (mem_filter.mpr ⟨mem_filter.mpr ⟨qf,xq⟩,yq⟩)
  subst q
  have sub : ({x,y,z,w} : Edge) ⊆ p := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have gap := sum_le_sum_of_subset (f := deg F) sub
  rw [h.row_sum p pf] at gap
  simp [xy,xz,xw,zy.symm,yw,zw,dx,dy,dz,dw] at gap

end Rows

/-- Degree-four geometry for a literal family of nine physical four-sets.
A transversal need not be assumed active or supplied in advance. -/
theorem original_star (F : Family) (nine : F.card = 9) (four : ∀ p ∈ F, p.card = 4)
    (linear : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1)
    (x : Site) (dx : deg F x = 4) :
    (active F).card = 13 ∧
    ∀ B C : Edge, B.card = 3 → (∀ p ∈ F, (B ∩ p).Nonempty) →
      C.card = 3 → (∀ p ∈ F, (C ∩ p).Nonempty) → B = C := by
  have h : Rows F := ⟨nine,four,linear⟩
  exact ⟨h.thirteen dx, fun _ _ b hb c hc => h.unique_triple dx b hb c hc⟩

end Stars15.Envelope
end
