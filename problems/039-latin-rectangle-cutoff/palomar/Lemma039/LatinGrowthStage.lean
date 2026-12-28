module

public import Lemma039.LatinGrowthCharges

@[expose] public section

open LatinPhase LatinSelect
noncomputable section
namespace LatinGrowth

def modulus (M p : ℕ) := M ^ (Nat.log M p / 96)

/-- All estimates precede the three-symbol and shared-deletion steps. -/
structure Stage (a η : ℝ) (m p q A : ℕ) [Fact p.Prime] : Prop where
  field : 5 ≤ p
  mod_ge : 2 ≤ m
  large : m^96 ≤ p
  levels : LatinDisc.levels p ^ 16 ≤ (m:ℝ)
  top : m^2*p ≤ m^112
  late : A < height m p
  small : loss m p ≤ η/2^98
  density : cutoff < ratio m
  below : B m < classes m a
  above : classes m a ≤ 2*m^2
  copies : a ≤ cutoff → m^2 < classes m a ∧ 0 < charge m (classes m a)
  simple : cutoff < a → classes m a ≤ m^2 ∧ charge m (classes m a) = 0
  widths : Sizes a m p (height m p) (full (classes m a) p)
  coefficient : rawUpper m p (classes m a) ≤ 2/3 * max (cutoff-a) 0 + η
  power : cutoff < a →
    (full (classes m a) p : ℝ) * rawUpper m p (classes m a) ^ 256 ≤ ((2:ℝ)^96)^256
  data : ∀ [NeZero m], Configuration a m p q (classes m a)

/-- The ordered input is obtained at every large prime, with no unknown
    modulus-dependent threshold between taking the prime and choosing m. -/
theorem stage_at {M q : ℕ} {a η : ℝ} (ha : 1/2 ≤ a) (ha1 : a < 1)
    (he : 0 < η) (hM : 2 ≤ M) (hd : cutoff < ratio M)
    (hs : cutoff < a → ratio M < a) (near : ratio M < cutoff + η/2 ∨ ratio M < a)
    (hq : 2 ≤ q) (gap : (q:ℝ)*a < q-1) (A : ℕ) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], Stage a η (modulus M p) p q A := by
  obtain ⟨e,pe,roomFor⟩ := room_threshold hq gap
  obtain ⟨L,small⟩ := loss_threshold (lt_min pe (by positivity : 0 < η / 2^98))
  obtain ⟨P,hP⟩ := prime_band M hM L
  refine ⟨max P (2*A+5),?_⟩
  intro p hp _
  have five : 5 ≤ p := by omega
  let j := Nat.log M p / 96
  let m := modulus M p
  obtain ⟨hj,ml,hm,b,_,hl,top⟩ := hP p (by omega)
  have eq : ratio m = ratio M := ratio_pow M j hM (by unfold j; omega)
  have d : cutoff < ratio m := by rw [eq]; exact hd
  have strict : cutoff < a → ratio m < a := by rw [eq]; exact hs
  have cl : ratio m < cutoff + η/2 ∨ ratio m < a := by rw [eq]; exact near
  have hi := (seed_half d)
  have w := wide_columns hm five hi ha ha1
  have r : A < half p := by unfold half; omega
  have k : A < height m p := by
    have pos := B_pos (show 0 < m from lt_of_lt_of_le (by decide) hm)
    exact r.trans_le (by unfold height; simpa only [one_mul] using
      Nat.mul_le_mul_right (half p) (show 1 ≤ B m from pos))
  obtain ⟨lo,up,_⟩ := classes_bounds m hm ha ha1
  obtain ⟨space,tiny⟩ := le_min_iff.mp (small m p hm ml hl).le
  obtain ⟨copy,simpCase⟩ := signs ha hm d strict
  refine ⟨five,hm,b,hl,top,k,tiny,d,lo,up,copy,simpCase,w,
    alias_close hm ha ha1 he cl tiny,?_,?_⟩
  · intro above
    exact price_power hm hl (w.old.trans top) (simpCase above).2
  · intro _
    exact configuration ha ha1 hm five b hl lo up w (roomFor _ space)

/-- At the boundary choose the support after the tolerance. -/
theorem growth {a η : ℝ} (ha : 1/2 ≤ a) (ha1 : a < 1) (he : 0 < η) :
    ∃ M q : ℕ, 2 ≤ M ∧ 2 ≤ q ∧ ∀ A : ℕ, ∃ P : ℕ,
      ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], Stage a η (modulus M p) p q A := by
  obtain ⟨M,hm,d,_,near,hs⟩ := seed a (η/2) (by positivity)
  obtain ⟨q,hq,gap⟩ := choose_gap ha1
  exact ⟨M,q,hm,hq,stage_at ha ha1 he hm d hs (Or.inl near) hq gap⟩

/-- Strictly above the boundary one support and one margin work before
    all tolerances and all height requests. -/
theorem strict_growth {a : ℝ} (gt : cutoff < a) (ha1 : a < 1) :
    ∃ M q : ℕ, 2 ≤ M ∧ 2 ≤ q ∧ ratio M < a ∧
      ∀ η : ℝ, 0 < η → ∀ A : ℕ, ∃ P : ℕ,
        ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], Stage a η (modulus M p) p q A := by
  obtain ⟨M,hm,d,_,_,hs⟩ := seed a 1 zero_lt_one
  obtain ⟨q,hq,gap⟩ := choose_gap ha1
  have ha : 1/2 ≤ a := (cutoff_between.1.trans gt).le
  exact ⟨M,q,hm,hq,hs gt, fun _ he => stage_at ha ha1 he hm d hs (Or.inr (hs gt)) hq gap⟩

end LatinGrowth
end
