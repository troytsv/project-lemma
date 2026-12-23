module

public import Lemma033.NutDegreeParameters
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

section
/-! Large finite sums of reciprocal primes in the class 1 mod q. -/
open ArithmeticFunction ArithmeticFunction.vonMangoldt Filter Topology

namespace NutDensity
noncomputable section

def weight (q n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod q) = 1 then (n : ℝ)⁻¹ else 0

private def other (q n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass (1 : ZMod q) n) / n

private def scaled (q : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (x - 1) * (residueClass (1 : ZMod q) n / (n : ℝ) ^ x)

private theorem scale_bound (q : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc 1 2) (n : ℕ) :
    scaled q x n ≤ weight q n + other q n := by
  unfold scaled weight other
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases hp : Nat.Prime n
  · by_cases hc : (n : ZMod q) = 1
    · simp only [hp, hc, and_self, ite_true, zero_div, add_zero, residueClass,
        Set.indicator_apply, Set.mem_ofPred_eq, vonMangoldt_apply_prime hp]
      rw [← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hr _)]
      have h := Real.add_one_le_exp (Real.log n * (x - 1))
      rw [← Real.rpow_def_of_pos hr] at h
      have he : (n : ℝ) ^ x = (n : ℝ) ^ (x - 1) * (n : ℝ) := by
        rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
      rw [he, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
      linarith
    · simp [hp, hc, residueClass]
  · simp only [hp, false_and, ite_false, zero_add]
    have h := residueClass_nonneg (1 : ZMod q) n
    apply (mul_le_of_le_one_left (div_nonneg h (Real.rpow_nonneg hr.le x)) (by linarith [hx.2])).trans
    refine div_le_div_of_nonneg_left h hr ?_
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_cast) hx.1.le

private theorem at_one (q n : ℕ) :
    Tendsto (fun x => scaled q x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [scaled]
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : ContinuousAt (fun x => scaled q x n) 1 := by
    exact (continuousAt_id.sub continuousAt_const).mul
      (continuousAt_const.div (Real.continuous_const_rpow hr.ne').continuousAt
        (Real.rpow_pos_of_pos hr _).ne')
  simpa only [scaled, sub_self, zero_mul] using hc.continuousWithinAt (s := Set.Ioi 1) |>.tendsto

theorem harmonic (q : ℕ) [NeZero q] : ¬Summable (weight q) := by
  intro hs
  let u := fun n => weight q n + other q n
  have hu : Summable u := hs.add (summable_residueClass_non_primes_div (1 : ZMod q))
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound (isUnit_one (M := ZMod q))
  let c := (q.totient : ℝ)⁻¹
  have hpos : 0 < c := inv_pos.mpr (mod_cast q.totient.pos_of_neZero)
  have key (T : Finset ℕ) : (∑ n ∈ T, u n) + c ≤ ∑' n, u n := by
    have ht : Tendsto (fun x => (∑ n ∈ T, (u n - scaled q x n)) + (c - (x - 1) * C))
        (𝓝[>] (1 : ℝ)) (𝓝 ((∑ n ∈ T, u n) + c)) := by
      have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
      have h₁ (n) (_ : n ∈ T) := (tendsto_const_nhds (x := u n)).sub (at_one q n)
      have h₂ := (tendsto_const_nhds (x := c)).sub ((hi.sub_const 1).mul_const C)
      simpa only [sub_zero, sub_self, zero_mul] using (tendsto_finsetSum T h₁).add h₂
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (1 : ℝ) < 2 from one_lt_two))] with x hx hy
    have h : x ∈ Set.Ioc 1 2 := ⟨hx, le_of_lt hy⟩
    have hx' : 0 < x - 1 := sub_pos.mpr h.1
    have hbound : ∀ n, scaled q x n ≤ u n := scale_bound q h
    have hf : Summable (scaled q x) := Summable.of_nonneg_of_le
      (fun n => mul_nonneg hx'.le (div_nonneg (residueClass_nonneg _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) x))) hbound hu
    have hlow : c - (x - 1) * C ≤ ∑' n, scaled q x n := by
      unfold scaled
      rw [tsum_mul_left]
      simpa only [mul_sub, mul_div_cancel₀ _ hx'.ne'] using mul_le_mul_of_nonneg_left (hC h) hx'.le
    have ht' := (hu.sub hf).sum_le_tsum T (fun n _ => sub_nonneg.mpr (hbound n))
    rw [hu.tsum_sub hf] at ht'
    exact (add_le_add ht' hlow).trans (by simp)
  have hlim := le_of_tendsto (hu.hasSum.add_const c) (Eventually.of_forall key)
  exact (not_le.mpr (lt_add_of_pos_right _ hpos)) hlim

theorem large_primes (q L : ℕ) [NeZero q] (A : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ L < p ∧ q ∣ p - 1) ∧
      A < ∑ p ∈ S, (p : ℝ)⁻¹ := by
  by_contra! H
  apply harmonic q
  let D := fun n : ℕ => n.Prime ∧ L < n ∧ (n : ZMod q) = 1
  let u := fun n : ℕ => if D n then (n : ℝ)⁻¹ else 0
  have hu : Summable u := by
    apply summable_of_sum_le (c := A) (fun i => by dsimp [u]; split <;> positivity)
    intro T
    unfold u
    rw [← Finset.sum_filter]
    apply H
    intro p hp
    obtain ⟨_, h, hl, hq⟩ := Finset.mem_filter.mp hp
    refine ⟨h, hl, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    rw [Nat.cast_sub h.one_le, Nat.cast_one, hq, sub_self]
  have hv : Summable (fun n => weight q n - u n) := by
    apply summable_of_ne_finset_zero (s := Finset.range (L+1))
    intro n hn
    have hn' : L < n := by simp only [Finset.mem_range] at hn; omega
    simp [weight, u, D, hn']
  simpa only [sub_add_cancel] using hv.add hu

end
end NutDensity
end

section
/-! A finite sieve for the frequency of prime divisors. -/
open Finset
namespace NutDensity
noncomputable section
open Classical

private theorem totient_bound (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p) :
    ((∏ p ∈ S, p).totient : ℝ) * (1 + ∑ p ∈ S, (p : ℝ)⁻¹) ≤ ↑(∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => h q (mem_insert_of_mem hq)
    have H := h p (mem_insert_self ..)
    have ho := H.one_le
    have cop : Nat.Coprime p (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr
      (fun q hq => (Nat.coprime_primes H (hS q hq)).mpr (by rintro rfl; contradiction))
    rw [prod_insert hp, sum_insert hp, Nat.totient_mul cop, Nat.totient_prime H,
      Nat.cast_mul, Nat.cast_sub ho,Nat.cast_one,Nat.cast_mul]
    let s := ∑ q ∈ S, (q : ℝ)⁻¹
    have hs : 0 ≤ s := sum_nonneg (fun _ _ => by positivity)
    have hx : ((p : ℝ) - 1) * (1 + ((p : ℝ)⁻¹ + s)) ≤ p * (1 + s) := by
      have he : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast H.ne_zero)
      nlinarith [show 0 ≤ (p : ℝ)⁻¹ from by positivity]
    calc
      _ = ((∏ q ∈ S, q).totient : ℝ) * ((p - 1 : ℝ) * (1 + ((p : ℝ)⁻¹ + s))) := by
        unfold s
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
        (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (ih hS) (Nat.cast_nonneg _))

private theorem periodic (M N : ℕ) (hm : 0 < M) :
    ((range N).filter (Nat.Coprime M)).card ≤ (N/M+1) * M.totient := by
  let T := (range M).filter (Nat.Coprime M)
  have e : ((range (N/M+1)) ×ˢ T).card = (N/M+1) * M.totient := by
    rw [card_product, card_range,Nat.totient_eq_card_coprime]
  rw [← e]
  apply card_le_card_of_injOn (fun n => (n/M,n%M))
  · intro a ha
    obtain ⟨h,g⟩ := mem_filter.mp ha
    have h' := @Nat.div_le_div_right a N M (mem_range.mp h).le
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h'),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hm),?_⟩⟩
    show Nat.gcd M (a%M) = 1
    rw [Nat.gcd_comm,← Nat.gcd_rec]
    exact g
  · intro a _ b _ ht
    obtain ⟨h,g⟩ := Prod.mk.inj ht
    exact (Nat.div_add_mod a M).symm.trans (by rw [h,g,Nat.div_add_mod])

/-- Number of failures in the interval [0,N). -/
def misses (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ((range N).filter (fun n => ¬P n)).card

def hits (S : Finset ℕ) (n : ℕ) := ∃ p ∈ S, p ∣ n

theorem cover (q L : ℕ) [NeZero q] {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ L < p ∧ q ∣ p - 1) ∧
      ∃ B : ℕ, ∀ N ≥ B, misses (hits S) N ≤ ε * N := by
  obtain ⟨S, hS, hlarge⟩ := large_primes q L (2/ε)
  let M := ∏ p ∈ S, p
  have hp (p) (h : p ∈ S) := (hS p h).1
  have hm : 0 < M := prod_pos fun i hi => (hp i hi).pos
  refine ⟨S,hS,M,fun N hn => ?_⟩
  have hf : (M.totient : ℝ) * (2/ε) ≤ M := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (totient_bound S hp)
    linarith
  have hφ : 2 * (M.totient : ℝ) ≤ ε * M := by
    rw [← mul_div_assoc,div_le_iff₀ he,mul_comm,mul_comm (M:ℝ)] at hf
    exact hf
  have hdiv : (↑(N/M+1) : ℝ) * (M : ℝ) ≤ 2 * N := by
    exact_mod_cast show (N/M+1) * M ≤ 2*N by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self N M
      omega
  have hb : misses (hits S) N ≤ ↑((N/M+1)*M.totient) := by
    unfold misses
    exact_mod_cast le_trans (card_le_card fun n hn' => by
      obtain ⟨h,g⟩ := mem_filter.mp hn'
      exact mem_filter.mpr ⟨h, Nat.coprime_prod_left_iff.mpr fun p h =>
        (hp p h).coprime_iff_not_dvd.mpr fun hd => g ⟨p,h,hd⟩⟩) (periodic M N hm)
  apply hb.trans
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)).trans
    (by rw [mul_left_comm,mul_left_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left hdiv he.le)

end
end NutDensity
end

section
open Finset
namespace NutDensity
noncomputable section
open Classical

def Almost (P : ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ N ≥ B, misses P N ≤ ε * N

variable {P Q R : ℕ → Prop}

theorem misses_mono (h : ∀ n, P n → Q n) (N : ℕ) : misses Q N ≤ misses P N := by
  unfold misses
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨lt,neg⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨lt,fun hp => neg (h n hp)⟩

theorem misses_pair (h : ∀ n, P n → Q n → R n) (N : ℕ) :
    misses R N ≤ misses P N + misses Q N := by
  unfold misses
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro n hn
  obtain ⟨lt,neg⟩ := mem_filter.mp hn
  by_cases p : P n
  · exact mem_union_right _ (mem_filter.mpr ⟨lt,fun q => neg (h n p q)⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨lt,p⟩)

theorem Almost.mono (hp : Almost P) (h : ∀ n, P n → Q n) : Almost Q := by
  intro ε he
  obtain ⟨B,hB⟩ := hp ε he
  exact ⟨B,fun N n => (misses_mono h N).trans (hB N n)⟩

theorem Almost.both (hp : Almost P) (hq : Almost Q) : Almost (fun n => P n ∧ Q n) := by
  intro ε he
  obtain ⟨B,hB⟩ := hp (ε/2) (half_pos he)
  obtain ⟨C,hC⟩ := hq (ε/2) (half_pos he)
  refine ⟨max B C,fun N hn => ?_⟩
  exact (misses_pair (P:=P) (Q:=Q) (fun _ => And.intro) N).trans <|
    (add_le_add (hB N (le_of_max_le_left hn)) (hC N (le_of_max_le_right hn))).trans
      (by rw [← add_mul,add_halves])

theorem Almost.late (B : ℕ) (h : ∀ n ≥ B, P n) : Almost P := by
  intro ε he
  obtain ⟨C,hc⟩ := exists_nat_gt ((B : ℝ) / ε)
  refine ⟨C,fun N hn => ?_⟩
  have h' : ((range N).filter (fun n => ¬P n)).card ≤ (range B).card := by
    apply card_le_card
    intro i hi
    exact mem_range.mpr (lt_of_not_ge fun hg => (mem_filter.mp hi).2 (h i hg))
  rw [card_range] at h'
  exact (Nat.cast_le.mpr h').trans ((div_le_iff₀' he).mp
    (hc.le.trans (by exact_mod_cast hn)))

/-- The witnesses may be chosen from a bounded range depending on the
tolerance but independent of the interval length. -/
def Often (F : ℕ → ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ T B : ℕ, ∀ U ≥ T, ∀ N ≥ B, misses (F U) N ≤ ε * N

theorem Often.both {F G : ℕ → ℕ → Prop} (f : Often F) (g : Often G) :
    Often (fun U n => F U n ∧ G U n) := by
  intro ε he
  obtain ⟨T,B,b⟩ := f (ε/2) (half_pos he)
  obtain ⟨S,C,c⟩ := g (ε/2) (half_pos he)
  refine ⟨max T S,max B C,fun U hu N hn => ?_⟩
  refine (misses_pair (P:=F U) (Q:=G U) (fun _ => And.intro) N).trans ?_
  exact (add_le_add (b U (le_of_max_le_left hu) N (le_of_max_le_left hn))
    (c U (le_of_max_le_right hu) N (le_of_max_le_right hn))).trans (by rw [← add_mul,add_halves])

theorem Often.family (S : Finset ℕ) {F : ℕ → ℕ → ℕ → Prop}
    (h : ∀ p ∈ S, Often (F p)) : Often (fun U n => ∀ p ∈ S, F p U n) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ε he
    exact ⟨0,0,fun _ _ _ _ => by simp [misses]; positivity⟩
  | @insert p S hp ih =>
    have g := (h p (mem_insert_self ..)).both (ih fun i hi => h i (mem_insert_of_mem hi))
    simpa only [forall_mem_insert] using g

def several (k : ℕ) (P : ℕ → Prop) := ∃ S : Finset ℕ, S.card = k ∧ ∀ p ∈ S, P p

/-- A prime q suitable for the h-label construction at order n. -/
def partner (h U n : ℕ) := ∃ q : ℕ, q.Prime ∧ h < q ∧ q ≤ U ∧ h-1 ∣ q-1 ∧ q ∣ n

theorem partners (h : ℕ) (hh : 5 ≤ h) : Often (partner h) := by
  intro ε he
  let : NeZero (h-1) := ⟨by omega⟩
  obtain ⟨S,hs,B,hb⟩ := cover (h-1) h he
  refine ⟨S.sup id,B,fun U hu N hn => le_trans (misses_mono ?_ _) (hb N hn)⟩
  rintro n ⟨q,hq,hd⟩
  obtain ⟨a,b,c⟩ := hs q hq
  exact ⟨q,a,b,(show q ≤ S.sup id from le_sup (f:=id) hq).trans hu,c,hd⟩

def fit (U n h : ℕ) := 5 ≤ h ∧ h ≤ U ∧ h ∣ n ∧ partner h U n

/-- Choose k distinct divisors h and a bounded partner for each. -/
theorem prime_choices (k L : ℕ) :
    Often (fun U n => several k (fun p => L < p ∧ fit U n p)) := by
  induction k generalizing L with
  | zero =>
    intro ε he
    refine ⟨0,0,fun _ _ _ _ => ?_⟩
    simp [misses,several]
    positivity
  | succ k ih =>
    intro ε he
    obtain ⟨S,hs,B,hb⟩ := cover 1 (max L 4) (half_pos he)
    have u : Often (fun U n => ∀ p ∈ S, partner p U n) :=
      .family S fun p hp => partners p (by have := (hs p hp).2.1; omega)
    obtain ⟨T,C,hc⟩ := (u.both (ih (max L (S.sup id)))) (ε/2) (half_pos he)
    refine ⟨max T (S.sup id),max B C, fun U hu N hn => ?_⟩
    refine le_trans ?_ ((add_le_add (hb N (le_of_max_le_left hn))
      (hc U (le_of_max_le_left hu) N (le_of_max_le_right hn))).trans
      (by rw [← add_mul,add_halves]))
    apply misses_pair
    rintro n ⟨p,hp,hd⟩ ⟨V,W,ht,w⟩
    have le : p ≤ S.sup id := le_sup (f:=id) hp
    have pn : p ∉ W := fun t => (not_lt_of_ge (le.trans (le_max_right ..))) (w p t).1
    refine ⟨insert p W,by rw [card_insert_of_notMem pn,ht],fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · obtain ⟨x,y⟩ := max_lt_iff.mp (hs _ hp).2.1
      exact ⟨x,y,le.trans (le_of_max_le_right hu),hd,V _ hp⟩
    exact ⟨(max_lt_iff.mp (w i hi).1).1,(w i hi).2⟩

theorem several.image {k : ℕ} (h : several k P) (f : ℕ → ℕ)
    (g : ∀ p, P p → Q (f p)) (inj : ∀ p, P p → ∀ t, P t → f p = f t → p = t) :
    several k Q := by
  obtain ⟨S,hs,d⟩ := h
  refine ⟨S.image f,(card_image_of_injOn ?_).trans hs,fun i hi => ?_⟩
  · exact fun i hi j hj => inj i (d i hi) j (d j hj)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact g j (d j hj)

/-- The proportion among the first N *odd* orders. -/
def OddAlmost (P : ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ N ≥ B,
    ((((range N).filter fun i => ¬P (2*i+1)).card : ℝ)) ≤ ε * N

theorem to_odds (h : Almost (fun n => Odd n → P n)) : OddAlmost P := by
  intro ε he
  obtain ⟨B,hb⟩ := h (ε/2) (half_pos he)
  refine ⟨B,fun N hn => ?_⟩
  have ha := hb (2*N) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ha
  apply le_trans _ ha
  unfold misses
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun i => 2*i+1)
  · intro i hi
    obtain ⟨lt,g⟩ := mem_filter.mp hi
    have := mem_range.mp lt
    simp only [mem_coe, mem_filter, mem_range]
    exact ⟨by omega, fun p => g (p ⟨i,rfl⟩)⟩
  · intro i _ j _ H
    change 2*i+1 = 2*j+1 at H
    omega

end
end NutDensity
end

section
/-! Quadratically many genuinely different graphs, all at one degree. -/
noncomputable section
open Nut19 Finset Classical
namespace NutDensity

/-- I indexes graphs on the very same finite vertex set. An arbitrary
graph isomorphism between entries forces their indices to coincide. -/
def families (N d : ℕ) (minimum : ℝ) : Prop :=
  ∃ (W I : Type) (_ : Fintype W) (_ : Fintype I), Fintype.card W=N ∧
    minimum ≤ (Fintype.card I : ℝ) ∧
    ∃ G : I → SimpleGraph W,
      (∀ i, IsNut (G i) ∧ HasVertexOrbits (G i) 2 ∧ HasEdgeOrbits (G i) 3 ∧
        regularDegree (G i) d) ∧
      ∀ i j, (G i ≃g G j) → i=j

theorem families.mono {N d : ℕ} {u v : ℝ} (h : families N d u) (hv : v ≤ u) :
    families N d v := by
  obtain ⟨W,I,F,T,w,l,g⟩ := h
  exact ⟨W,I,F,T,w,hv.trans l,g⟩

theorem families.exists_graph {N d : ℕ} {u : ℝ} (h : families N d u) (hu : 0 < u) :
    ExistsNutOfOrder N := by
  obtain ⟨W,I,F,T,w,l,G,a,_⟩ := h
  have pos : 0 < Fintype.card I := by exact_mod_cast hu.trans_le l
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
  exact ⟨W,F,w,G i,(a i).1,(a i).2.1,(a i).2.2.1⟩

def pick {r : ℕ} (o : Odd r) (i : ↥(choices r)) : Slopes r where
  t := i.val.1
  b := i.val.2
  ht := (half_mem o).mp (mem_product.mp (mem_filter.mp i.property).1).1
  hb := (half_mem o).mp (mem_product.mp (mem_filter.mp i.property).1).2

theorem counted {h q r : ℕ} (lo : 5 ≤ h) (oh : Odd h) (hq : q.Prime) (d : h-1 ∣ q-1)
    (o : Odd r) (hr : 5 ≤ r) :
    families (h*q*r) (2*h) (countFormula r) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  rw [Nat.succ_sub_one] at d
  have hx : Even x := by have := Nat.odd_iff.mp oh; rw [Nat.even_iff]; omega
  have oq : Odd q := by
    apply hq.odd_of_ne_two
    have := Nat.le_of_dvd (by have := hq.one_lt; omega : 0 < q-1) d
    omega
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero r := ⟨by omega⟩
  obtain ⟨F⟩ := frame (by omega) hx d
  have big : 3 ≤ x := by omega
  have valid (i : ↥(choices r)) : safe r (pick o i).t (pick o i).b := (mem_filter.mp i.property).2
  refine ⟨Vert q r x,↥(choices r),inferInstance,inferInstance,card_vert ..,?_,
    fun i => net F (pick o i),fun i => realized_frame F _ oq o hx big (valid i),?_⟩
  · rw [Fintype.card_coe,exact_choices r o]
  · intro i j e
    have a := rigid big o (net_nut F (pick o i) oq o big (valid i)) e
    exact Subtype.ext (Prod.ext (congrArg Slopes.t a) (congrArg Slopes.b a))

theorem abundance {h q r : ℕ} (lo : 5 ≤ h) (oh : Odd h) (hq : q.Prime) (d : h-1 ∣ q-1)
    (o : Odd r) (hr : 5 ≤ r) :
    families (h*q*r) (2*h) ((r:ℝ)^2 / 40) := by
  apply (counted lo oh hq d o hr).mono
  rw [← exact_choices _ o]
  exact usable_choices r o hr

end NutDensity
end
end

section
/-! The density statement uses the first N odd orders as denominator.
The coefficient may depend on the desired tolerance but does not depend
on N. All graphs at a chosen degree are pairwise nonisomorphic. -/
noncomputable section
open Finset Classical
namespace NutDensity

def rich (k L : ℕ) (c : ℝ) (n : ℕ) : Prop :=
  several k (fun d => L < d ∧ families n d (c * (n:ℝ)^2))

def Typical (F : ℝ → ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ N ≥ B,
    (((range N).filter (fun i => ¬F c (2*i+1))).card : ℝ) ≤ ε * N

private def ratio (U : ℕ) : ℝ := 1/(40*(U:ℝ)^4)

private theorem coeff {U : ℕ} (hp : 0 < U) : 0 < ratio U := by
  unfold ratio
  positivity

private theorem convert_bound {U h q r : ℕ} (u : 0 < U) (a : h ≤ U) (b : q ≤ U) :
    ratio U * ((↑(h*q*r):ℝ)^2) ≤ (r:ℝ)^2 / 40 := by
  have z : h*q*r ≤ U^2*r := Nat.mul_le_mul_right _ ((Nat.mul_le_mul a b).trans_eq (sq _).symm)
  have c : (↑(h*q*r):ℝ)^2 ≤ ((U:ℝ)^2*r)^2 := by exact_mod_cast Nat.pow_le_pow_left z 2
  refine (mul_le_mul_of_nonneg_left c (coeff u).le).trans_eq ?_
  unfold ratio
  have nz : (U:ℝ) ≠ 0 := by positivity
  field_simp

private theorem via (F : ℝ → ℕ → Prop) {A : ℕ → ℕ → Prop} (a : Often A) (L : ℕ)
    (h : ∀ U ≥ L, 0 < U → ∀ n ≥ 5*U^2, Odd n → A U n → F (ratio U) n) :
    Typical F := by
  intro ε he
  obtain ⟨T,B,hb⟩ := a (ε/2/2) (half_pos (half_pos he))
  let U := max T L + 1
  have u : 0 < U := Nat.succ_pos _
  obtain ⟨C,hc⟩ := (Almost.late (5*U^2) (P:=fun n => 5*U^2 ≤ n) (fun _ v => v))
    (ε/2/2) (half_pos (half_pos he))
  refine ⟨ratio U,coeff u,max B C,fun N hn => ?_⟩
  let P := fun n => Odd n → F (ratio U) n
  have m : misses P (2*N) ≤ ε/2 * ↑(2*N) := by
    refine (misses_pair (P:=A U) (Q:=fun n => 5*U^2 ≤ n)
      (fun n x y o => h U (by unfold U; omega) u n y o x) (2*N)).trans ?_
    refine (add_le_add (hb U (by unfold U; omega) (2*N) (by omega)) (hc (2*N) (by omega))).trans ?_
    rw [← add_mul, add_halves]
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at m
  apply le_trans _ m
  unfold misses
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun i => 2*i+1)
  · intro i hi
    obtain ⟨lt,g⟩ := mem_filter.mp hi
    have := mem_range.mp lt
    simp only [mem_coe,mem_filter,mem_range]
    exact ⟨by omega,fun p => g (p ⟨i,rfl⟩)⟩
  · intro i _ j _ H
    change 2*i+1=2*j+1 at H
    omega

theorem typical_rich (k L : ℕ) : Typical (rich k L) := by
  apply via _ (prime_choices k L) 0
  intro U _ hu n hn o h
  apply h.image (fun p => 2*p) _ (by intros; omega)
  rintro p ⟨hp,a,c,g,q,hq,lt,e,d,z⟩
  have cp : p.Coprime q := Nat.Coprime.symm (hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) lt))
  obtain ⟨r,rfl⟩ := cp.mul_dvd_of_dvd_of_dvd g z
  obtain ⟨l,m⟩ := Nat.odd_mul.mp o
  have bound : 5 ≤ r := by
    apply (Nat.le_of_mul_le_mul_left _ (by positivity : 0 < U^2))
    rw [mul_comm _ 5]
    exact hn.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul c e).trans_eq (sq U).symm))
  exact ⟨by omega,(abundance a (Nat.odd_mul.mp l).1 hq d m bound).mono (convert_bound hu c e)⟩

/-- Fixed label count h, so the order is h times an odd multiplier. -/
theorem typical_fixed (h : ℕ) (a : 5 ≤ h) (o : Odd h) :
    Typical (fun c n => families (h*n) (2*h) (c * (↑(h*n):ℝ)^2)) := by
  apply via _ (partners h a) h
  rintro U l hu n hn y ⟨q,hq,_,e,d,r,rfl⟩
  have bound : 5 ≤ r := by
    apply (Nat.le_of_mul_le_mul_left _ hq.pos)
    rw [mul_comm _ 5]
    exact le_trans (Nat.mul_le_mul_left 5 (by nlinarith : q ≤ U^2)) hn
  rw [← mul_assoc h q r]
  exact (abundance a o hq d (Nat.odd_mul.mp y).2 bound).mono (convert_bound hu l e)

end NutDensity
end
end

section
/-! An explicit quadratic lower bound at each prescribed degree. -/
noncomputable section
open Nut19 Finset Classical
namespace NutDensity.Lift

theorem counted {h B q w r : ℕ} (labels : 3≤h) (o : Odd h) (pos : 0<B)
    (hq : q.Prime) (hw : w.Prime) (lq : h<q) (lw : 8*B^2<w)
    (x : h-1 ∣ q-1) (b : B ∣ w-1)
    (cp : Nat.Coprime q (r*w)) (cw : Nat.Coprime w r) (u : Odd r) (lr : 5≤r) :
    families (h*q*w*r) (2*h*B) (countFormula r) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  rw [Nat.succ_sub_one] at x
  have em : Even m := by have := Nat.odd_iff.mp o; rw [Nat.even_iff]; omega
  let : Fact q.Prime := ⟨hq⟩
  let : Fact w.Prime := ⟨hw⟩
  let : NeZero r := ⟨by omega⟩
  obtain ⟨F⟩ := frame (by omega) em x
  obtain ⟨C⟩ := make_cosets pos lw b
  have D : Bounds q r w m B := ⟨by omega,em,lq,pos,lw,u,cp,cw⟩
  have good (i : ↥(choices r)) : safe r (pick u i).t (pick u i).b := (mem_filter.mp i.property).2
  refine ⟨Vertex q r w m,↥(choices r),inferInstance,inferInstance,order ..,?_,
    fun i => graph F C (pick u i),fun i => realized F C _ D (good i),?_⟩
  · rw [Fintype.card_coe,exact_choices r u]
  · intro i j e
    have a := rigid D (by omega) (nut F C (pick u i) D (good i)) e
    exact Subtype.ext (Prod.ext (congrArg Slopes.t a) (congrArg Slopes.b a))

theorem abundance {h B q w r : ℕ} (labels : 3≤h) (o : Odd h) (pos : 0<B)
    (hq : q.Prime) (hw : w.Prime) (lq : h<q) (lw : 8*B^2<w)
    (x : h-1 ∣ q-1) (b : B ∣ w-1)
    (cp : Nat.Coprime q (r*w)) (cw : Nat.Coprime w r) (u : Odd r) (lr : 5≤r) :
    families (h*q*w*r) (2*h*B) ((r:ℝ)^2 / 40) := by
  apply (counted labels o pos hq hw lq lw x b cp cw u lr).mono
  rw [← exact_choices _ u]
  exact usable_choices r u lr

end NutDensity.Lift
end
end

section
/-! A finite sieve with large prime divisors occurring exactly once. -/
noncomputable section
open Finset Classical
namespace NutDensity

theorem tail (S : Finset ℕ) (L : ℕ) (pos : 0<L) (large : ∀ p∈S, L<p) :
    ∑ p∈S, 1 / (p:ℝ)^2 ≤ 1/(L:ℝ) := by
  induction S using Finset.induction_on_min generalizing L with
  | empty => simp
  | insert p S gt ih =>
    have h := large p (mem_insert_self ..)
    have u : p∉S := fun g => (gt p g).false
    rw [sum_insert u]
    apply (add_le_add_right (ih p (by omega) gt) _).trans
    have a : (0:ℝ)<L := by exact_mod_cast pos
    have b : (L:ℝ)+1≤p := by exact_mod_cast h
    have c : (0:ℝ)<p := by linarith
    field_simp
    nlinarith

private def squares (N p : ℕ) := (range N).filter (fun n => 0<n ∧ p*p ∣ n)

private theorem square_count (p N : ℕ) (pos : 0<p) :
    ((squares N p).card:ℝ) ≤ (N:ℝ)*(1/(p:ℝ)^2) := by
  have h : (squares N p).card≤(Ioc 0 (N/(p*p))).card := by
    apply card_le_card_of_injOn (fun n => n/(p*p))
    · intro n hn
      obtain ⟨b,a,c⟩ := mem_filter.mp hn
      refine mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd a c) (Nat.mul_pos pos pos),
        Nat.div_le_div_right (mem_range.mp b).le⟩
    · intro n hn m hm e
      exact (Nat.mul_div_cancel' (mem_filter.mp hn).2.2).symm.trans
        ((congrArg (fun x => p*p*x) e).trans (Nat.mul_div_cancel' (mem_filter.mp hm).2.2))
  rw [Nat.card_Ioc,Nat.sub_zero] at h
  apply (Nat.cast_le.mpr h).trans
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),sq]
  exact_mod_cast Nat.div_mul_le_self N (p*p)

/-- Select a prime from the prescribed progression, excluding its multiples of order two. -/
def once (m L U n : ℕ) :=
  ∃ p : ℕ, p.Prime ∧ L<p ∧ p≤U ∧ m∣p-1 ∧ p∣n ∧ ¬p*p∣n

theorem find_once (m L : ℕ) [NeZero m] : Often (once m L) := by
  intro ε he
  obtain ⟨a,ha⟩ := exists_nat_gt (4/ε)
  let l := max a L + 1
  have hi : 4/ε ≤ (l:ℝ) := ha.le.trans (by exact_mod_cast (show a≤l by unfold l; omega))
  have hp : (0:ℝ)<l := by unfold l; positivity
  have bound : 1/(l:ℝ) ≤ ε/4 := by rw [div_le_iff₀ hp]; nlinarith [(div_le_iff₀ he).mp hi]
  obtain ⟨S,hs,b,hb⟩ := cover m l (half_pos he)
  refine ⟨S.sup id,max b l,fun U hu N hn => ?_⟩
  have le : (l:ℝ)≤N := by exact_mod_cast (le_of_max_le_right hn)
  have one : (1:ℝ) ≤ (ε/4)*N :=
    ((div_le_iff₀ hp).mp bound).trans (mul_le_mul_of_nonneg_left le (by positivity))
  let X := S.biUnion (squares N)
  have u : (X.card:ℝ) ≤ (ε/4)*N := by
    apply (Nat.cast_le.mpr (show X.card≤∑ i∈S, (squares N i).card from card_biUnion_le)).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum (fun p g => square_count p N (hs p g).1.pos)).trans
    rw [←mul_sum,mul_comm (ε/4)]
    exact mul_le_mul_of_nonneg_left
      ((tail S l (Nat.succ_pos _) (fun p g => (hs p g).2.1)).trans bound) (by positivity)
  let M := (range N).filter (fun n => ¬hits S n)
  have sub : (range N).filter (fun n => ¬once m L U n) ⊆ M ∪ insert 0 X := by
    intro n h
    obtain ⟨r,e⟩ := mem_filter.mp h
    by_cases nz : n=0
    · exact mem_union_right _ (mem_insert.mpr (.inl nz))
    by_cases ht : hits S n
    · obtain ⟨p,g,d⟩ := ht
      obtain ⟨prime,t,v⟩ := hs p g
      have sq : p*p∣n := by
        by_contra b'
        exact e ⟨p,prime,by unfold l at t; omega,
          le_trans (show p≤S.sup id from le_sup (f:=id) g) hu,v,d,b'⟩
      exact mem_union_right _ (mem_insert_of_mem (mem_biUnion.mpr
        ⟨p,g,mem_filter.mpr ⟨r,Nat.pos_of_ne_zero nz,sq⟩⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨r,ht⟩)
  have v : (M.card:ℝ) ≤ ε/2*N := hb N (le_of_max_le_left hn)
  have z := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_insert_le 0 X) M.card))
  unfold misses
  apply (Nat.cast_le.mpr z).trans
  push_cast
  linarith

end NutDensity
end
end
