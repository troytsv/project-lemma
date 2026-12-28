import LatinMoments
import LatinSignals

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

/-- A tagged partition of [0,1]. Repeated endpoints are harmless. -/
structure Tagged (n : ℕ) (x tag : ℕ → ℝ) (δ : ℝ) : Prop where
  start : x 0 = 0
  stop : x n = 1
  cells : ∀ i < n, 0 ≤ x i ∧ x i ≤ tag i ∧ tag i ≤ x (i+1) ∧ x (i+1) ≤ 1 ∧ x (i+1)-x i ≤ δ

def area (f : ℝ → ℝ) (n : ℕ) (x tag : ℕ → ℝ) :=
  ∑ i ∈ range n, (x (i+1) - x i) * f (tag i)

/-- The ordinary tagged-sum definition, with arbitrary partitions and tags. -/
def Riemann (f : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (x tag : ℕ → ℝ), Tagged n x tag δ → |area f n x tag - A| < ε

theorem tagged_exists {δ : ℝ} (pos : 0 < δ) :
    ∃ (n : ℕ) (x tag : ℕ → ℝ), Tagged n x tag δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have np : 0 < (n:ℝ) := (one_div_pos.mpr pos).trans hn
  have gap : 1/(n:ℝ) ≤ δ := by
    rw [div_le_iff₀ np,mul_comm]
    exact ((div_lt_iff₀ pos).mp hn).le
  refine ⟨n, (fun i => (i:ℝ)/n), (fun i => (i:ℝ)/n), by simp, div_self np.ne', ?_⟩
  intro i hi
  have v : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  rw [Nat.cast_add,Nat.cast_one,add_div]
  have a : 0 ≤ (i:ℝ)/n := by positivity
  have b : (i:ℝ)/n + 1/n ≤ 1 := by rw [← add_div,div_le_iff₀ np,one_mul]; exact v
  exact ⟨a,le_rfl,le_add_of_nonneg_right (one_div_pos.mpr np).le,b,
    by rw [add_sub_cancel_left]; exact gap⟩

theorem riemann_unique {f : ℝ → ℝ} {A B : ℝ} (ha : Riemann f A) (hb : Riemann f B) :
    A = B := by
  by_contra h
  have e : 0 < |A-B|/2 := by exact half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨u,pu,au⟩ := ha _ e
  obtain ⟨v,pv,av⟩ := hb _ e
  obtain ⟨n,x,y,t⟩ := tagged_exists (lt_min pu pv)
  have mono (z : ℝ) (le : min u v ≤ z) : Tagged n x y z := by
    refine ⟨t.start,t.stop,fun i hi => ?_⟩
    obtain ⟨a,b,c,d,g⟩ := t.cells i hi
    exact ⟨a,b,c,d,g.trans le⟩
  have c := au _ _ _ (mono u (min_le_left _ _))
  rw [abs_sub_comm] at c
  linarith only [c,av _ _ _ (mono v (min_le_right _ _)),abs_sub_le A (area f n x y) B]

private def weight (x : ℕ → ℝ) (i : ℕ) (t : ℝ) := hit (x i) t - hit (x (i+1)) t

private theorem grid_sum {δ : ℝ} {n : ℕ} {x tag : ℕ → ℝ} (h : Tagged n x tag δ)
    {t : ℝ} (lo : 0 < t) (hi : t < 1) : ∑ i ∈ range n, weight x i t = 1 := by
  have q := sum_range_sub (fun j => hit (x j) t) n
  simp only [sum_sub_distrib,h.start,h.stop,hit,ite_eq_left lo.le,ite_eq_right (not_le.mpr hi)] at q
  unfold weight
  rw [sum_sub_distrib]
  unfold hit
  linarith only [q]

theorem tagged_error {f : ℝ → ℝ} {A L : ℝ} (pos : 0 ≤ L)
    (lip : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |f u - f v| ≤ L*|u-v|)
    (S₀ : Finset ℝ) (exact_on : ∀ {S : Finset ℝ} (q : Rule S), S₀ ⊆ S → q.val f = A)
    {δ : ℝ} {n : ℕ} {x tag : ℕ → ℝ} (h : Tagged n x tag δ) :
    |area f n x tag - A| ≤ L*δ := by
  let S := S₀ ∪ (range (n+1)).image x
  obtain ⟨q⟩ := rule_exists S
  have mem (i : ℕ) (hi : i ≤ n) : x i ∈ S :=
    mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)
  let step := fun t => ∑ i ∈ range n, f (tag i) * weight x i t
  have eq : q.val step = area f n x tag := by
    unfold step area
    rw [q.sum]
    apply sum_congr rfl
    intro i i0
    have hi := mem_range.mp i0
    obtain ⟨a,b,c,d,_⟩ := h.cells i hi
    simp only [weight,q.mul,q.sub,q.hit_mass (mem i hi.le) a (b.trans (c.trans d)),
      q.hit_mass (mem (i+1) hi) (a.trans (b.trans c)) d]
    ring
  rw [← eq, ← exact_on q subset_union_left, ← q.sub]
  apply q.norm
  intro t lo hi
  have one := grid_sum h lo hi
  have splitSum : step t - f t =
      ∑ i ∈ range n, (f (tag i) - f t)*weight x i t := by
    simp only [step,sub_mul,sum_sub_distrib,← mul_sum,one,mul_one]
  rw [splitSum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range n, (L*δ)*weight x i t := by
      apply sum_le_sum
      intro i i0
      obtain ⟨a,b,c,d,w⟩ := h.cells i (mem_range.mp i0)
      unfold weight hit
      by_cases l : x i ≤ t
      · by_cases r : x (i+1) ≤ t
        · simp [l,r]
        · have u : |tag i - t| ≤ δ := by
            exact abs_le.mpr ⟨by linarith,by linarith⟩
          simp only [ite_eq_left l,ite_eq_right r,sub_zero,mul_one]
          exact (lip _ _ (a.trans b) (c.trans d) lo.le hi.le).trans
            (mul_le_mul_of_nonneg_left u pos)
      · have r : ¬ x (i+1) ≤ t := fun rt => l (b.trans (c.trans rt))
        simp [l,r]
    _ = _ := by rw [← mul_sum,one,mul_one]

theorem riemann_exact {f : ℝ → ℝ} {A L : ℝ} (pos : 0 ≤ L)
    (lip : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |f u - f v| ≤ L*|u-v|)
    (S₀ : Finset ℝ) (exact_on : ∀ {S : Finset ℝ} (q : Rule S), S₀ ⊆ S → q.val f = A) :
    Riemann f A := by
  intro ε he
  have p : 0 < ε/(L+1) := by positivity
  refine ⟨_, p,fun n x y h => (tagged_error pos lip S₀ exact_on h).trans_lt ?_⟩
  have e := mul_div_cancel₀ ε (show L+1 ≠ 0 by positivity)
  rw [add_mul,one_mul] at e
  linarith only [p,e]

private theorem abs_majorant {S : Finset ℝ} (q : Rule S) (s0 : 0 ∈ S)
    {f g : ℝ → ℝ} (B : ℝ) (maj : ∀ t, 0 < t → t < 1 → |f t| ≤ g t ∧ g t ≤ B) :
    |q.val f| ≤ q.val g := by
  have cons : q.val (fun _ => B) = B := by
    rw [show (fun _ : ℝ => B) = poly B 0 0 by funext t; simp [poly],q.baseline s0]
    simp
  have a : |q.val (fun t => B + f t - g t)| ≤ B := by
    apply q.norm
    intro t lo hi
    obtain ⟨h,l⟩ := maj t lo hi
    rw [abs_le] at h ⊢
    constructor <;> linarith only [h.1,h.2,l]
  have b : |q.val (fun t => B - f t - g t)| ≤ B := by
    apply q.norm
    intro t lo hi
    obtain ⟨h,l⟩ := maj t lo hi
    rw [abs_le] at h ⊢
    constructor <;> linarith only [h.1,h.2,l]
  rw [q.sub,q.add,cons,abs_le] at a
  rw [q.sub,q.sub,cons,abs_le] at b
  exact abs_le.mpr ⟨by linarith only [b.2],by linarith only [a.2]⟩

/-- A control increasing by at least the oscillation of f allows jumps. -/
theorem variation_error {f M : ℝ → ℝ} {A : ℝ}
    (var : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → |f u - f v| ≤ M v-M u)
    (S₀ : Finset ℝ) (exact_on : ∀ {S : Finset ℝ} (q : Rule S), S₀ ⊆ S → q.val f = A)
    {δ : ℝ} {n : ℕ} {x tag : ℕ → ℝ} (h : Tagged n x tag δ) :
    |area f n x tag - A| ≤ δ * (M 1-M 0) := by
  let S := S₀ ∪ (range (n+1)).image x
  obtain ⟨q⟩ := rule_exists S
  have mem (i : ℕ) (hi : i ≤ n) : x i ∈ S :=
    mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)
  have s0 : 0 ∈ S := h.start ▸ mem 0 (Nat.zero_le _)
  have eq (i : ℕ) (hi : i < n) :
      q.val (weight x i) = x (i+1)-x i := by
    obtain ⟨a,b,c,d,_⟩ := h.cells i hi
    unfold weight
    rw [q.sub,q.hit_mass (mem i hi.le) a (b.trans (c.trans d)),
      q.hit_mass (mem (i+1) hi) (a.trans (b.trans c)) d]
    ring
  have split : q.val (fun t => ∑ i ∈ range n, ((f (tag i)-f t) * weight x i t)) =
      area f n x tag - A := by
    let step := fun t => ∑ i ∈ range n, f (tag i) * weight x i t
    have e : q.val step = area f n x tag := by
      unfold step area
      rw [q.sum]
      apply sum_congr rfl
      intro i hi
      rw [q.mul,eq i (mem_range.mp hi),mul_comm]
    rw [← e,← exact_on q subset_union_left,← q.sub]
    apply q.congr
    intro t lo hi
    simp only [step,sub_mul,sum_sub_distrib,← mul_sum,grid_sum h lo hi,mul_one]
  rw [← split,q.sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have tel : M 1-M 0 = ∑ i ∈ range n, (M (x (i+1))-M (x i)) := by
    simpa only [h.start,h.stop] using (sum_range_sub (fun i => M (x i)) n).symm
  rw [tel,mul_sum]
  refine sum_le_sum ?_
  intro i hi
  have lt := mem_range.mp hi
  obtain ⟨a,b,c,d,w⟩ := h.cells i lt
  let B := M (x (i+1)) - M (x i)
  have bn : 0 ≤ B := (abs_nonneg _).trans (var _ _ a (b.trans c) d)
  have top : q.val (fun t => B * weight x i t) ≤ δ * B := by
    rw [q.mul,eq i lt,mul_comm]
    exact mul_le_mul_of_nonneg_right w bn
  refine (abs_majorant q s0 B ?_).trans top
  intro t _ _
  unfold weight hit
  by_cases l : x i ≤ t
  · by_cases r : x (i+1) ≤ t
    · simp [l,r,bn]
    · simp only [ite_eq_left l,ite_eq_right r,sub_zero,mul_one,le_refl,and_true]
      have t1 := (not_le.mp r).le
      have ma := var _ _ a b (c.trans d)
      have mb := var _ _ (a.trans b) c d
      have mc := var _ _ a l (t1.trans d)
      have md := var _ _ (a.trans l) t1 d
      unfold B
      rcases le_total t (tag i) with h'|h'
      · rw [abs_sub_comm]
        refine (var _ _ (a.trans l) h' (c.trans d)).trans ?_
        linarith only [(abs_nonneg _).trans mc,(abs_nonneg _).trans mb]
      · refine (var _ _ (a.trans b) h' (t1.trans d)).trans ?_
        linarith only [(abs_nonneg _).trans ma,(abs_nonneg _).trans md]
  · have r : ¬ x (i+1) ≤ t := fun rt => l (b.trans (c.trans rt))
    simp [l,r,bn]

theorem riemann_jumps {f M : ℝ → ℝ} {A : ℝ}
    (var : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → |f u - f v| ≤ M v-M u)
    (S₀ : Finset ℝ) (exact_on : ∀ {S : Finset ℝ} (q : Rule S), S₀ ⊆ S → q.val f = A) :
    Riemann f A := by
  intro ε he
  have nonneg := (abs_nonneg _).trans (var 0 1 le_rfl zero_le_one le_rfl)
  have p : 0 < ε/(M 1-M 0+1) := by positivity
  refine ⟨_, p,fun n x y h => (variation_error var S₀ exact_on h).trans_lt ?_⟩
  have e := div_mul_cancel₀ ε (show M 1-M 0+1 ≠ 0 by positivity)
  rw [mul_add,mul_one] at e
  linarith only [p,e]

end LatinCalibration
end
