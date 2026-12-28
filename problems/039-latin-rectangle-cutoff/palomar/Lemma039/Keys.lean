module

public import Lemma039.Labels

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {E : Type*} {m p : ℕ}

def key (z : E → H m) (g : E → ℝ → ℝ) (b : H m) (a : E) (s : ZMod p) :=
  g a (score (theta b (z a)) s)

def rowKey (z : E → H m) (g : E → ℝ → ℝ) (q : H m × ZMod p) (u : E × ZMod p) :=
  key z g q.1 u.1 (q.2*u.2)

structure Compatible (τ : E → E) (z : E → H m) (g : E → ℝ → ℝ) : Prop where
  involutive : Function.Involutive τ
  phase : ∀ a, z (τ a) = -z a
  even : ∀ a, g (τ a) = g a

variable [NeZero m] [Fact p.Prime]
  {τ : E → E} {z : E → H m} {g : E → ℝ → ℝ}
  {T : Finset (ZMod p)} {j : ZMod p}

theorem key_neg (z : E → H m) (g : E → ℝ → ℝ) (b : H m) (a : E) (s : ZMod p) :
    key z g (-b) a (-s) = key z g b a s := by
  rw [key, key, neg_score]

theorem Compatible.key_tau (h : Compatible τ z g) (b : H m) (a : E) (s : ZMod p) :
    key z g b (τ a) (-s) = key z g b a s := by
  rw [key,key,h.even,h.phase,score,score,
    ← ((arg_neg s).add (theta_neg b (z a))).folded_eq,← neg_add,folded_neg]

variable [Fintype E]

theorem sum_involution (h : Function.Involutive τ) (f : E → ℝ) :
    ∑ a, f (τ a) = ∑ a, f a :=
  Equiv.sum_comp (show E ≃ E from ⟨τ,τ,h,h⟩) f

theorem Compatible.key_even (h : Compatible τ z g) (b : H m) (s : ZMod p) (f : ℝ → ℝ) :
    ∑ a, f (key z g b a (-s)) = ∑ a, f (key z g b a s) := by
  rw [← sum_involution h.involutive (fun a => f (key z g b a (-s)))]
  simp only [h.key_tau]

/-- The identity holds for every test function. The full multiset is twice
    the observed one even when a key has ties or a phase is self-opposite. -/
theorem Compatible.half_pool (h : Compatible τ z g) (hT : Transversal T) (hj : j ∈ T)
    (b : H m) (f : ℝ → ℝ) :
    2 * (∑ u ∈ symbols E T, f (rowKey z g (b,j) u)) =
      ∑ a : E, ∑ s ∈ LatinPhase.star p, f (key z g b a s) := by
  let F (s : ZMod p) := ∑ a, f (key z g b a s)
  have he (x : ZMod p) : F (j * -x) = F (j*x) := by
    rw [mul_neg]
    exact h.key_even b _ f
  rw [symbols,sum_product,sum_comm]
  change 2 * (∑ y ∈ T, F (j*y)) = _
  rw [hT.sum_even (fun x => F (j*x)) he, sum_mul_star (hT.ne_zero hj)]
  unfold F
  exact sum_comm

/-- Contribution of one observed key to the normalized tie midpoint. -/
def credit (u v : ℝ) : ℝ := if u < v then 1 else if u = v then 1/2 else 0

def rowMid (T : Finset (ZMod p)) (z : E → H m) (g : E → ℝ → ℝ)
    (q : H m × ZMod p) (u : E × ZMod p) :=
  (∑ v ∈ symbols E T, credit (rowKey z g q v) (rowKey z g q u)) / (symbols E T).card

def mid (z : E → H m) (g : E → ℝ → ℝ) (b : H m) (a : E) (s : ZMod p) :=
  (∑ c : E, ∑ t ∈ LatinPhase.star p, credit (key z g b c t) (key z g b a s)) /
    ((Fintype.card E:ℝ) * width p)

theorem Compatible.row_mid (h : Compatible τ z g) (hT : Transversal T) (hj : j ∈ T)
    (b : H m) (a : E) (x : ZMod p) :
    rowMid T z g (b,j) (a,x) = mid z g b a (j*x) := by
  rw [rowMid, mid, ← h.half_pool hT hj b (fun u => credit u (key z g b a (j*x))),
    ← hT.symbol_count (E := E), mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem mid_neg (z : E → H m) (g : E → ℝ → ℝ) (b : H m) (a : E) (s : ZMod p) :
    mid z g (-b) a (-s) = mid z g b a s := by
  rw [mid,mid,key_neg]
  congr 1
  apply sum_congr rfl
  intro c _
  rw [← sum_mul_star (neg_ne_zero.mpr one_ne_zero : (-1:ZMod p) ≠ 0)
    (fun t => credit (key z g (-b) c t) (key z g b a s))]
  simp only [neg_one_mul,key_neg]

def midDist (z : E → H m) (g : E → ℝ → ℝ) (a c : E) (b : H m) (s t : ZMod p) :=
  |mid z g b a s - mid z g b c t|

theorem mid_symmetric (p : ℕ) [Fact p.Prime] (z : E → H m) (g : E → ℝ → ℝ) (a c : E) :
    symmetricData (p := p) (midDist z g a c) := by
  intro b _ s t
  simp only [midDist,mid_neg]

theorem Compatible.mid_tau (h : Compatible τ z g) (b : H m) (a : E) (s : ZMod p) :
    mid z g b (τ a) (-s) = mid z g b a s := by
  simp only [mid,h.key_tau]

end LatinPhase
end
