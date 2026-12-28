module

public import Lemma039.LatinGrowthColumns
public import Lemma039.LatinGrowthSeed

@[expose] public section

open LatinPhase LatinSelect
noncomputable section
namespace LatinGrowth

/-- Upper price for one unrepaired array. -/
def rawUpper (m p C : ℕ) := charge m C + (2:ℝ)^96 * loss m p

theorem alias_close {m p : ℕ} {a η : ℝ} (hm : 2 ≤ m) (ha : 1/2 ≤ a) (ha1 : a < 1)
    (he : 0 < η) (near : ratio m < cutoff + η/2 ∨ ratio m < a)
    (low : loss m p ≤ η/2^98) :
    rawUpper m p (classes m a) ≤ 2/3 * max (cutoff-a) 0 + η := by
  have ap : 0 < a := by linarith only [ha]
  have x : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have mp := zero_lt_one.trans_le x
  have dd : a/(m:ℝ)^2 ≤ loss m p := by
    refine le_trans ?_ (loss_dominates hm p).1
    rw [div_le_div_iff₀ (by positivity) mp,one_mul,sq]
    exact mul_le_mul_of_nonneg_right (ha1.le.trans x) mp.le
  have hmax : max (ratio m-a) 0 ≤ max (cutoff-a) 0 + η/2 := by
    have h := le_max_left (cutoff-a) (0:ℝ)
    have h' := le_max_right (cutoff-a) (0:ℝ)
    refine max_le ?_ (by linarith only [he,h'])
    rcases near with b|b
    · linarith only [b,h]
    · linarith only [b,h',he]
  unfold rawUpper
  linarith only [dd,charge_bound m hm ap,hmax,low,he]

theorem price_power {m p C n : ℕ} (hm : 2 ≤ m) (hl : LatinDisc.levels p ^ 16 ≤ (m:ℝ))
    (hn : n ≤ m^112) (zero : charge m C = 0) :
    (n:ℝ)*rawUpper m p C ^ 256 ≤ ((2:ℝ)^96)^256 := by
  rw [rawUpper,zero,zero_add]
  have lp := loss_pos hm p
  exact normalized_rate hm hl hn (by positivity) le_rfl

theorem signs {a : ℝ} (ha : 1/2 ≤ a) {m : ℕ} (hm : 2 ≤ m)
    (h : cutoff < ratio m) (hs : cutoff < a → ratio m < a) :
    (a ≤ cutoff → m^2 < classes m a ∧ 0 < charge m (classes m a)) ∧
    (cutoff < a → classes m a ≤ m^2 ∧ charge m (classes m a) = 0) := by
  have ap : 0 < a := by linarith only [ha]
  refine ⟨fun le => need_copy m hm ap (le.trans_lt h),fun lt => ?_⟩
  exact ⟨(classes_le_iff m hm ap).mpr (hs lt).le,charge_zero m hm ap (hs lt).le⟩

/-- A common class system and array. Both new widths get numerical margins. -/
def Configuration (a : ℝ) (m p q C : ℕ) [NeZero m] [Fact p.Prime] : Prop :=
  ∃ A : Pack m C, Arranged p A ∧
    let : Fintype A.E := A.finite
    let k := height m p
    let N := full C p
    ∀ n : ℕ, forCeil k a ≤ n → n ≤ forFloor k a → ColumnInput m p k N n q A.E

theorem configuration {a : ℝ} (ha : 1/2 ≤ a) (ha1 : a < 1) {m p q C : ℕ}
    [NeZero m] [Fact p.Prime] (hm : 2 ≤ m) (hp : 5 ≤ p) (small : m^96 ≤ p)
    (hl : LatinDisc.levels p ^ 16 ≤ (m:ℝ)) (lo : B m < C) (hi : C ≤ 2*m^2)
    (w : Sizes a m p (height m p) (full C p)) (space : Room a (loss m p) q) :
    Configuration a m p q C := by
  obtain ⟨A⟩ := pack m C (lt_of_le_of_lt (Nat.zero_le _) lo) hi
  let : Fintype A.E := A.finite
  let : Nonempty A.E := A.ne
  have card : Fintype.card A.E = C := A.card
  refine ⟨A,arranged A hm hp small hl lo hi,?_⟩
  dsimp only
  intro n low high
  exact inputs A.E hm hp small ha ha1 (by rw [card]; exact lo) (by rw [card]; exact hi)
    (by rw [card]) w low high space

end LatinGrowth
end
