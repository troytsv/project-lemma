module

public import Latin011.ShortfallMinorant
public import Latin011.RankBridge

@[expose] public section

open Finset LatinRectangle LatinShortfall

namespace LatinFullKernel
open Data

def sampling (k q d : ℕ) : ℚ := rankInterp (fun i => profile i k) q d

private theorem rank_point (cert : MeshBounds) {q : ℕ} (hq : 0 < q)
    (a b : ℕ) (ha : a < 48*q) (hb : b < 48*q) :
    (1492992 * (rankInterp knot q a + rankInterp knot q b) +
        score terms (fun k => sampling k q a) (fun k => sampling k q b)) /
        149299200000 ≤ max 0 ((2:ℚ)/3 - ((a:ℚ)+b)/(48*q)) := by
  let s (d : ℕ) : ℚ := ((d%q : ℕ) : ℚ)/q
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have hr (d : ℕ) : 0 ≤ s d := by unfold s; positivity
  have hr' (d : ℕ) : s d ≤ 1 := by
    apply (div_le_iff₀ hq').mpr
    simp only [one_mul]
    exact_mod_cast (Nat.mod_lt d hq).le
  have h := patch_bound cert (a/q) (b/q) ((Nat.div_lt_iff_lt_mul hq).mpr ha)
    ((Nat.div_lt_iff_lt_mul hq).mpr hb) (s a) (s b) (hr a) (hr' a) (hr b) (hr' b)
  rw [expanded_patch] at h
  have coord (d : ℕ) : (((d/q : ℕ) : ℚ)+s d)/48 = (d:ℚ)/(48*q) := by
    have hd : ((d%q : ℕ) : ℚ)+(q:ℚ)*((d/q : ℕ) : ℚ) = d := by
      exact_mod_cast Nat.mod_add_div d q
    unfold s
    field_simp
    linarith
  rw [coord, coord] at h
  rw [show (2:ℚ)/3 - ((a:ℚ)+b)/(48*q) = 2/3 - a/(48*(q:ℚ)) - b/(48*q) by ring]
  exact h

private theorem weighted_nonneg {I : Type*} [Fintype I] (w : List Weight)
    (a b : I → I → ℕ → ℚ)
    (hyp : ∀ e ∈ w, 0 ≤ ∑ i : I, ∑ j : I,
      (a i j e.1 * b i j e.2.1 + a i j e.2.1 * b i j e.1)) :
    0 ≤ ∑ i : I, ∑ j : I, score w (a i j) (b i j) := by
  induction w with
  | nil => simp [score]
  | cons e w ih =>
    have hh := hyp e List.mem_cons_self
    simp only [sum_add_distrib] at hh
    have hw := ih (fun f hf => hyp f (List.mem_cons_of_mem e hf))
    simp only [score, List.map_cons, List.sum_cons, sum_add_distrib, ← mul_sum] at hw ⊢
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hh) hw

theorem finite_of_certificate (cert : MeshBounds) (q : ℕ) (hq : 0 < q)
    (L : Rectangle 2 (48*q))
    (hpos : ∀ (k l : Fin 10) (x y : Fin (48*q) → Fin (48*q)),
      0 ≤ ∑ u, ∑ v, sampling k q (rankGap (x u).val (x v).val) *
        sampling l q (rankGap (y u).val (y v).val)) :
    (1047949:ℚ)/9600000 ≤ imbalance L/((48*q:ℕ):ℚ)^3 +
      2*(((48*q:ℕ):ℚ)+1)/(3*((48*q:ℕ):ℚ)^2) := by
  let x := L.pos 0
  let y := L.pos 1
  let gap (p : Equiv.Perm (Fin (48*q))) (u v : Fin (48*q)) := rankGap (p u).val (p v).val
  have eqdist (u v) : distance L u v = (gap x u v : ℚ) + gap y u v := by
    simp [distance, Fin.sum_univ_two, gap, cast_rankGap, x, y]
  have wpos : 0 ≤ ∑ u, ∑ v, score terms (fun k => sampling k q (gap x u v))
      (fun k => sampling k q (gap y u v)) := by
    apply weighted_nonneg
    intro e he
    have hkl : e.1 < 10 ∧ e.2.1 < 10 := by
      have := List.all_eq_true.mp weights_in_range e he
      simpa using this
    simp only [sum_add_distrib]
    exact add_nonneg (hpos ⟨_,hkl.1⟩ ⟨_,hkl.2⟩ x y) (hpos ⟨_,hkl.2⟩ ⟨_,hkl.1⟩ x y)
  have point (u v : Fin (48*q)) := rank_point cert hq (gap x u v) (gap y u v)
    (rankGap_lt _ _) (rankGap_lt _ _)
  have hsum := sum_le_sum (s := univ) (fun u _ =>
    sum_le_sum (s := univ) (fun v _ => point u v))
  have hcompat (u v) : max 0 ((2:ℚ)/3-((gap x u v:ℚ)+gap y u v)/(48*q)) =
       max ((2:ℚ)/3-distance L u v/((48*q:ℕ):ℚ)) 0 := by rw [eqdist, max_comm]; push_cast; rfl
  simp_rw [hcompat] at hsum
  simp only [← sum_div, sum_add_distrib, ← mul_sum] at hsum
  have hx := rankInterp_perm_mean knot 48 q (by decide) hq x
  have hy := rankInterp_perm_mean knot 48 q (by decide) hq y
  have hbase : 2 * gridMoment 48 knot / 100000 = (1047949:ℚ)/9600000 := by decide +kernel
  have hend : knot 48 ≤ knot 0 := by decide +kernel
  have hn : 0 < 48*q := by omega
  have hn' : (0:ℚ) < ((48*q:ℕ):ℚ)^2 := by positivity
  apply le_trans _ (normalized_shortfall_le hn L)
  apply (le_div_iff₀ hn').mpr
  rw [div_le_iff₀ (by norm_num : (0:ℚ) < 149299200000)] at hsum
  rw [div_eq_iff hn'.ne'] at hx hy
  change (∑ u, ∑ v, rankInterp knot q (gap x u v)) = _ at hx
  change (∑ u, ∑ v, rankInterp knot q (gap y u v)) = _ at hy
  have hcorr : 0 ≤ (knot 0-knot 48)/(3*((48*q:ℕ):ℚ)^2) :=
    div_nonneg (sub_nonneg.mpr hend) (by positivity)
  have hx' := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hcorr : gridMoment 48 knot ≤ _) hn'.le
  rw [← hx] at hx'
  have hy' := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hcorr : gridMoment 48 knot ≤ _) hn'.le
  rw [← hy] at hy'
  have hb := congrArg (fun z : ℚ => z * ((48*q:ℕ):ℚ)^2) hbase
  change (2 * gridMoment 48 knot / 100000) * _ = ((1047949:ℚ)/9600000) * _ at hb
  linarith only [hsum, wpos, hx', hy', hb]

end LatinFullKernel
