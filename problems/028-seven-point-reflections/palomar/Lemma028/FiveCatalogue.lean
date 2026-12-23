module

public import Lemma028.FiveBridge
public import Lemma028.FiveChecked

@[expose] public section

namespace Reflection019.FiveLinear

open Finset

private theorem normal_swap12 (r s t : Row) : normal s r t = (normal r s t).smul (-1) := by
  ext <;> simp [normal, minor, Row.smul] <;> ring

private theorem normal_swap23 (r s t : Row) : normal r t s = (normal r s t).smul (-1) := by
  ext <;> simp [normal, minor, Row.smul] <;> ring

private theorem normal_self12 (r s : Row) : normal r r s = Row.zero := by
  ext <;> simp [normal, minor, Row.zero] <;> ring

private theorem normal_self23 (r s : Row) : normal r s s = Row.zero := by
  ext <;> simp [normal, minor, Row.zero] <;> ring

private theorem Row.neg_ne_zero {r : Row} (h : r ≠ Row.zero) : r.smul (-1) ≠ Row.zero := by
  cases r
  simpa [Row.smul, Row.zero] using h

private theorem antipair_eval {r s : Row} {g : Fin 4 → ℚ}
    (hr : r.eval g = 0) (hs : s.eval g = 0) (i : Fin 4) : (anti r s i).eval g = 0 := by
  simp [anti, hr, hs]

private theorem pairSpan_eval {r s t : Row} {g : Fin 4 → ℚ} {k a b : ℤ}
    (hr : r.eval g = 0) (hs : s.eval g = 0) (hk : k ≠ 0)
    (he : t.smul k = (r.smul a).add (s.smul b)) : t.eval g = 0 := by
  have h := congrArg (fun u : Row => u.eval g) he
  simp only [Row.eval_add, Row.eval_smul, hr, hs, mul_zero, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hk)

private theorem normal_dot_antisym (a b c d : Row) :
    (normal a b c).dot d = - (normal a b d).dot c := by
  simp [normal, minor, Row.dot]
  ring

private theorem dot_sub (r s q : Row) : (r.sub s).dot q = r.dot q - s.dot q := by
  simp [Row.dot, Row.sub, Row.add, Row.smul]
  ring

private theorem dot_comm (r s : Row) : r.dot s = s.dot r := by
  simp [Row.dot, mul_comm]

private theorem catalogue_shape_data (b : List ℤ) (hb : b ∈ fiveCatalogue) :
    b.length = 5 ∧ b[0]! = 0 := by
  have h : fiveCatalogue.all (fun b => decide (b.length = 5 ∧ b[0]! = 0)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)

private theorem eval_proportional (r n : Row) {g : Fin 4 → ℚ} {d : ℚ}
    (h : ∀ i, g i = d * (n.coord i : ℚ)) : r.eval g = d * (r.dot n : ℚ) := by
  simp only [Row.eval, h, Row.dot, Int.cast_add, Int.cast_mul]
  change (r.a : ℚ)*(d*n.a) + r.b*(d*n.b) + r.c*(d*n.c) + r.d*(d*n.d) = _
  ring

private theorem proportional_uniSign (n : Row) {g : Fin 4 → ℚ} {d : ℚ} (hd : d ≠ 0)
    (hg : ∀ i, 0 < g i) (h : ∀ i, g i = d * (n.coord i : ℚ)) : uniSign n = true := by
  have h0 : 0 < d * (n.a : ℚ) := h 0 ▸ hg 0
  have h1 : 0 < d * (n.b : ℚ) := h 1 ▸ hg 1
  have h2 : 0 < d * (n.c : ℚ) := h 2 ▸ hg 2
  have h3 : 0 < d * (n.d : ℚ) := h 3 ▸ hg 3
  rcases lt_or_gt_of_ne hd with hm | hm
  · have neg (y : ℚ) (hy : 0 < d*y) : y < 0 := by
      rcases mul_pos_iff.mp hy with hp | hp
      · linarith [hp.1]
      · exact hp.2
    have h0' : (n.a : ℚ) < 0 := neg _ h0
    have h1' : (n.b : ℚ) < 0 := neg _ h1
    have h2' : (n.c : ℚ) < 0 := neg _ h2
    have h3' : (n.d : ℚ) < 0 := neg _ h3
    simp only [uniSign, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨by exact_mod_cast h0', by exact_mod_cast h1',
      by exact_mod_cast h2', by exact_mod_cast h3'⟩
  · have pos (y : ℚ) (hy : 0 < d*y) : 0 < y := by
      rcases mul_pos_iff.mp hy with hp | hp
      · exact hp.2
      · linarith [hp.1]
    have h0' : 0 < (n.a : ℚ) := pos _ h0
    have h1' : 0 < (n.b : ℚ) := pos _ h1
    have h2' : 0 < (n.c : ℚ) := pos _ h2
    have h3' : 0 < (n.d : ℚ) := pos _ h3
    simp only [uniSign, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl ⟨by exact_mod_cast h0', by exact_mod_cast h1',
      by exact_mod_cast h2', by exact_mod_cast h3'⟩

private theorem proportional_count (n : Row) {g : Fin 4 → ℚ} {d : ℚ} (hd : d ≠ 0)
    (h : ∀ i, g i = d * (n.coord i : ℚ)) : (values g).card = valueCount n := by
  have hvalues : values g =
      (univ.image fun i : Fin 20 => (out i).dot n).image (fun z : ℤ => d * (z : ℚ)) := by
    rw [image_image]
    simp only [values, Function.comp_def, eval_proportional _ _ h]
  rw [hvalues, card_image_of_injective]
  · exact (valueCount_eq n).symm
  · intro a b hab
    exact_mod_cast (mul_left_cancel₀ hd hab)

private theorem model_shape {B : Finset ℚ} {x : Fin 5 → ℚ}
    (he : univ.image x = B) {n : Row} {d : ℚ} (hd : d ≠ 0)
    (hg : ∀ i, gaps x i = d * (n.coord i : ℚ)) (hn : n.a ≠ 0)
    {b : List ℤ} (hb : b ∈ fiveCatalogue) (hm : proportional n (baseGap b) = true) :
    HasAffineShape B (asRational b.toFinset) := by
  obtain ⟨hlen,hzero⟩ := catalogue_shape_data b hb
  simp only [proportional, decide_eq_true_eq] at hm
  let m := baseGap b
  have hma : (m.a : ℚ) ≠ 0 := by exact_mod_cast hm.1
  have hna : (n.a : ℚ) ≠ 0 := by exact_mod_cast hn
  let s : ℚ := d * n.a / m.a
  have hscale : s ≠ 0 := div_ne_zero (mul_ne_zero hd hna) hma
  have heq : ∀ i : Fin 4, gaps x i = s * (m.coord i : ℚ) := by
    intro i
    rw [hg i]
    have hb' : (n.a : ℚ)*m.b = (m.a : ℚ)*n.b := by exact_mod_cast hm.2.1
    have hc' : (n.a : ℚ)*m.c = (m.a : ℚ)*n.c := by exact_mod_cast hm.2.2.1
    have hd' : (n.a : ℚ)*m.d = (m.a : ℚ)*n.d := by exact_mod_cast hm.2.2.2
    fin_cases i
    · change d * n.a = (d * n.a / m.a) * m.a
      field_simp
    · change d * n.b = (d * n.a / m.a) * m.b
      field_simp
      linear_combination -hb'
    · change d * n.c = (d * n.a / m.a) * m.c
      field_simp
      linear_combination -hc'
    · change d * n.d = (d * n.a / m.a) * m.d
      field_simp
      linear_combination -hd'
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  have h3 := heq 3
  change x 1 - x 0 = s * ((b[1]! - b[0]! : ℤ) : ℚ) at h0
  change x 2 - x 1 = s * ((b[2]! - b[1]! : ℤ) : ℚ) at h1
  change x 3 - x 2 = s * ((b[3]! - b[2]! : ℤ) : ℚ) at h2
  change x 4 - x 3 = s * ((b[4]! - b[3]! : ℤ) : ℚ) at h3
  push_cast at h0 h1 h2 h3
  have hpoint (i : Fin 5) : x i = affine (x 0) s (b[i.val]! : ℚ) := by
    fin_cases i
    · change x 0 = x 0 + s * b[0]!
      simp [hzero]
    · change x 1 = x 0 + s * b[1]!
      simp only [hzero, Int.cast_zero, sub_zero] at h0
      linarith
    · change x 2 = x 0 + s * b[2]!
      simp only [hzero, Int.cast_zero, sub_zero] at h0
      linarith
    · change x 3 = x 0 + s * b[3]!
      simp only [hzero, Int.cast_zero, sub_zero] at h0
      linarith
    · change x 4 = x 0 + s * b[4]!
      simp only [hzero, Int.cast_zero, sub_zero] at h0
      linarith
  refine ⟨x 0, s, hscale, ?_⟩
  rw [← he]
  ext z
  constructor
  · rintro hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨(b[i.val]! : ℚ), ?_, (hpoint i).symm⟩
    apply mem_image_of_mem
    apply List.mem_toFinset.mpr
    have hi : i.val < b.length := by rw [hlen]; exact i.isLt
    rw [getElem!_pos b i.val hi]
    exact List.getElem_mem hi
  · rintro hz
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
    obtain ⟨i, hi, hui⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
    have hi' : i < 5 := by rwa [hlen] at hi
    refine mem_image.mpr ⟨⟨i,hi'⟩, mem_univ _, ?_⟩
    have hbi : b[i]! = u := (getElem!_pos b i hi).trans hui
    have hf := hpoint ⟨i,hi'⟩
    change x ⟨i,hi'⟩ = affine (x 0) s (b[i]! : ℚ) at hf
    rwa [hbi] at hf

private theorem finishTriple {B : Finset ℚ} {x : Fin 5 → ℚ}
    (hx : StrictMono x) (he : univ.image x = B) (hf : ProgressionFree B)
    (hv : (values (gaps x)).card ≤ 16) {i j k : Fin 45} (hij : i < j) (hjk : j < k)
    (hi : (collisionRow i).eval (gaps x) = 0) (hj : (collisionRow j).eval (gaps x) = 0)
    (hk : (collisionRow k).eval (gaps x) = 0)
    (hn : normal (collisionRow i) (collisionRow j) (collisionRow k) ≠ Row.zero) :
    ∃ b ∈ fiveCatalogue, HasAffineShape B (asRational b.toFinset) := by
  let n := normal (collisionRow i) (collisionRow j) (collisionRow k)
  have hpos := gaps_positive hx
  obtain ⟨d,hd,hg⟩ := normal_proportional _ _ _ _ hi hj hk (hpos 0) hn
  have hu := proportional_uniSign n hd hpos hg
  have hna : n.a ≠ 0 := by
    intro h
    have hh := hg 0
    change gaps x 0 = d * (n.a : ℚ) at hh
    have h' : gaps x 0 = 0 := by
      simpa [h] using hh
    exact (hpos 0).ne' h'
  have hin (i : Fin 5) : x i ∈ B := he ▸ mem_image_of_mem _ (mem_univ _)
  have hnoAp (r : Row) (hr : r ∈ apRows) : r.dot n ≠ 0 := by
    intro hz
    exact ap_eval_nonzero hx hin hf r hr (by simp [eval_proportional r n hg, hz])
  have hcount : ¬ 17 ≤ valueCount n := by
    rw [← proportional_count n hd hg]
    omega
  have hcheck : normalCheck n = true := normal_cert hij hjk
  simp only [normalCheck, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.any_eq_true] at hcheck
  rcases hcheck with ((((hzero | hsign) | hap) | hnum) | hshape)
  · exact (hn hzero).elim
  · simp [hu] at hsign
  · obtain ⟨r,hr,hzero⟩ := hap
    exact (hnoAp r hr hzero).elim
  · exact (hcount hnum).elim
  · obtain ⟨b,hb,hm⟩ := hshape
    exact ⟨b, hb, model_shape he hd hg hna hb hm⟩

private theorem finishPair {B : Finset ℚ} {x : Fin 5 → ℚ}
    (hx : StrictMono x) (he : univ.image x = B) (hf : ProgressionFree B)
    (hv : (values (gaps x)).card ≤ 16) {i j : Fin 45} (hij : i < j)
    (hi : (collisionRow i).eval (gaps x) = 0) (hj : (collisionRow j).eval (gaps x) = 0) :
    ∃ b ∈ fiveCatalogue, HasAffineShape B (asRational b.toFinset) := by
  let r := collisionRow i
  let s := collisionRow j
  have hcert : pairVoteValid r s (voteAt i j.val) = true := pair_cert hij
  have hp := gaps_positive hx
  generalize hVote : voteAt i j.val = v at hcert
  cases v with
  -- Distinct normal projections force an equality independent of the first two rows.
  | witness probe q =>
    simp only [pairVoteValid, decide_eq_true_eq] at hcert
    obtain ⟨hq,hcount⟩ := hcert
    rw [valueCount_eq] at hcount
    obtain ⟨u,v,huv,heq,hn⟩ := collision_of_projection hv (fun u => (out u).dot q) hcount
    obtain ⟨k,hk⟩ := get_collision hp huv heq
    have hk' : (collisionRow k).eval (gaps x) = 0 := by simp [hk, heq]
    have hz : normal r s (collisionRow k) ≠ Row.zero := by
      intro hz
      have hd := normal_dot_antisym r s (collisionRow k) probe
      rw [hz, ← hq, hk, dot_comm q, dot_sub] at hd
      have hd' : 0 = -((out u).dot q - (out v).dot q) := by
        simpa [Row.dot, Row.zero] using hd
      exact hn (by linarith)
    by_cases hki : k < i
    · have hs1 : normal r (collisionRow k) s ≠ Row.zero := by
        rw [normal_swap23]
        exact Row.neg_ne_zero hz
      have hs2 : normal (collisionRow k) r s ≠ Row.zero := by
        rw [normal_swap12]
        exact Row.neg_ne_zero hs1
      exact finishTriple hx he hf hv hki hij hk' hi hj hs2
    · have hik : i < k := by
        refine lt_of_le_of_ne (le_of_not_gt hki) ?_
        intro hik
        subst k
        apply hz
        dsimp [r, s]
        rw [normal_swap23, normal_self12]
        decide
      rcases lt_trichotomy k j with hkj | rfl | hjk
      · have hs1 : normal r (collisionRow k) s ≠ Row.zero := by
          rw [normal_swap23]
          exact Row.neg_ne_zero hz
        exact finishTriple hx he hf hv hik hkj hi hk' hj hs1
      · exact (hz (normal_self23 r s)).elim
      · exact finishTriple hx he hf hv hij hjk hi hj hk' hz
  | sign l =>
    exact (((anti r s l).oneSign_eval_ne_zero hp hcert) (antipair_eval hi hj l)).elim
  | ap a k ca cb =>
    simp only [pairVoteValid, decide_eq_true_eq] at hcert
    obtain ⟨ha,hk,heq⟩ := hcert
    have hin (i : Fin 5) : x i ∈ B := he ▸ mem_image_of_mem _ (mem_univ _)
    have hm : apRows[a]! ∈ apRows := by
      rw [getElem!_pos apRows a ha]
      exact List.getElem_mem ha
    exact (ap_eval_nonzero hx hin hf _ hm (pairSpan_eval hi hj hk heq)).elim

theorem catalogue_of_ordered {B : Finset ℚ} {x : Fin 5 → ℚ}
    (hx : StrictMono x) (he : univ.image x = B) (hf : ProgressionFree B)
    (hv : (values (gaps x)).card ≤ 16) :
    ∃ b ∈ fiveCatalogue, HasAffineShape B (asRational b.toFinset) := by
  have hp := gaps_positive hx
  have hid : 17 ≤ (univ.image (fun i : Fin 20 => i)).card := by simp
  obtain ⟨a,b,hab,heq,_⟩ := collision_of_projection hv (fun i : Fin 20 => i) hid
  obtain ⟨i,hi⟩ := get_collision hp hab heq
  have hi' : (collisionRow i).eval (gaps x) = 0 := by simp [hi, heq]
  -- Projecting along the first row forces a second collision in a different direction.
  obtain ⟨hperp,hcount⟩ := line_cert i
  rw [valueCount_eq] at hcount
  obtain ⟨c,e,hce,heq',hne⟩ := collision_of_projection hv
    (fun u => (out u).dot (firstData i)) hcount
  obtain ⟨j,hj⟩ := get_collision hp hce heq'
  have hj' : (collisionRow j).eval (gaps x) = 0 := by simp [hj, heq']
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact finishPair hx he hf hv hij hi' hj'
  · rw [hj, dot_sub] at hperp
    exact (hne (sub_eq_zero.mp hperp)).elim
  · exact finishPair hx he hf hv hji hj' hi'

end Reflection019.FiveLinear

namespace Reflection019

open Finset FiveLinear

theorem five_rigid {B : Finset ℚ} (hc : B.card = 5) (hf : ProgressionFree B)
    (h : (reflections B).card ≤ 21) :
    ∃ b ∈ fiveCatalogue, HasAffineShape B (asRational b.toFinset) := by
  let e := B.orderEmbOfFin hc
  have he : univ.image e = B := by
    ext z
    simp only [mem_image, mem_univ, true_and]
    change z ∈ Set.range e ↔ z ∈ B
    rw [B.range_orderEmbOfFin hc]
    rfl
  have hin (i : Fin 5) : e i ∈ B := he ▸ mem_image_of_mem _ (mem_univ _)
  exact catalogue_of_ordered e.strictMono he hf (values_small hc e.strictMono hin hf h)

end Reflection019
