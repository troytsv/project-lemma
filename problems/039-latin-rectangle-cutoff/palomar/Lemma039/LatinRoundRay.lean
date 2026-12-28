module

public import Lemma039.LatinRoundMinimum

@[expose] public section

open Filter LatinSelect
noncomputable section
namespace LatinRound

def ray (h : ℕ → ℕ) := liminf (fun n : ℕ => best (h n) n) atTop

/-- Bound the set of eventual lower bounds both ways. This avoids
    inferring a real liminf from an empty or unbounded set. -/
private theorem ray_bounds (h : ℕ → ℕ) (legal : ∀ n, h n ≤ n) (z : ℝ)
    (often : ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ n, A < n ∧ best (h n) n ≤ z + ε) :
    0 ≤ ray h ∧ ray h ≤ z := by
  let D := {b : ℝ | ∀ᶠ n in atTop, b ≤ best (h n) n}
  have base : (0:ℝ) ∈ D := by
    refine (eventually_gt_atTop (0:ℕ)).mono fun n hn => ?_
    obtain ⟨_,_,nonneg,_⟩ := minimum hn (legal n)
    exact nonneg
  have cap : z ∈ upperBounds D := by
    intro b hb
    obtain ⟨A,hA⟩ := eventually_atTop.1 hb
    by_contra! bad
    obtain ⟨n,hn,small⟩ := often ((b-z)/2) (by linarith only [bad]) A
    linarith only [hA n hn.le,small,bad]
  change 0 ≤ sSup D ∧ sSup D ≤ z
  exact ⟨le_csSup ⟨z,cap⟩ base,csSup_le ⟨0,base⟩ cap⟩

/-- Direct inequalities for the two actual real liminf values. -/
theorem bounds (a : ℝ) (ha : 1/2 ≤ a) (hi : a < 1) :
    let z := 2/3 * max (cutoff - a) 0
    (0 ≤ ray (fun n => ⌊a*(n:ℝ)⌋₊) ∧ ray (fun n => ⌊a*(n:ℝ)⌋₊) ≤ z) ∧
    (0 ≤ ray (fun n => ⌈a*(n:ℝ)⌉₊) ∧ ray (fun n => ⌈a*(n:ℝ)⌉₊) ≤ z) := by
  have mul (n : ℕ) : a*(n:ℝ) ≤ n :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) hi.le
  have ceil (n : ℕ) : ⌈a*(n:ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr (mul n)
  have floor (n : ℕ) : ⌊a*(n:ℝ)⌋₊ ≤ n := (Nat.floor_le_ceil _).trans (ceil n)
  refine ⟨ray_bounds _ floor _ ?_, ray_bounds _ ceil _ ?_⟩
  · intro ε he A
    obtain ⟨k,hk,s,t,l,u,_,_,_,hf,_,F,_,hF,_⟩ := small a ha hi ε he A
    have big := hk.trans_le (l.trans u)
    refine ⟨s,big,?_⟩
    rw [hf]
    exact (via_board (Nat.zero_le A |>.trans_lt big) (l.trans u) F).2.trans hF
  · intro ε he A
    obtain ⟨k,hk,s,t,l,_,_,_,_,_,hc,_,C,_,hC⟩ := small a ha hi ε he A
    have big := hk.trans_le l
    refine ⟨t,big,?_⟩
    rw [hc]
    exact (via_board (Nat.zero_le A |>.trans_lt big) l C).2.trans hC

theorem vanishing (a : ℝ) (ha : cutoff ≤ a) (hi : a < 1) :
    ray (fun n => ⌊a*(n:ℝ)⌋₊) = 0 ∧ ray (fun n => ⌈a*(n:ℝ)⌉₊) = 0 := by
  have h := bounds a (cutoff_between.1.le.trans ha) hi
  dsimp only at h
  rw [max_eq_right (sub_nonpos.mpr ha), mul_zero] at h
  exact ⟨le_antisymm h.1.2 h.1.1,le_antisymm h.2.2 h.2.1⟩

end LatinRound
end
