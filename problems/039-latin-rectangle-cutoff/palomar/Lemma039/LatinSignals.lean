module

public import Lemma039.LatinTentMoments
public import Lemma039.LatinTentGeometry
public import Lemma039.LatinHull

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

theorem control_ends : control 0 = 0 ∧ control 1 = 0 := by
  norm_num [control,tri,max_def,min_def]

theorem control_lip (u v : ℝ) : |control v - control u| ≤ 32 * |v-u| := by
  have h := abs_le.mp (tri_lip 0 (1/4) u v)
  have k := abs_le.mp (tri_lip (1/2) (1/4) u v)
  unfold control
  exact abs_le.mpr ⟨by linarith only [h.1,k.2],by linarith only [h.2,k.1]⟩

theorem control_bound (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : |control t| ≤ 32 := by
  have h := control_lip 0 t
  rw [control_ends.1,sub_zero,sub_zero,abs_of_nonneg lo] at h
  linarith only [h,hi]

def controlCuts := cuts 0 (1/4) ∪ cuts (1/2) (1/4)

theorem control_moment {S : Finset ℝ} (q : Rule S) (hc : controlCuts ⊆ S) :
    q.val (fun t => (1-2*t)*control t) = 1 := by
  have e : (fun t => (1-2*t)*control t) =
      fun t => 16*((1-2*t)*tri 0 (1/4) t - (1-2*t)*tri (1/2) (1/4) t) := by
    funext t
    unfold control
    ring
  rw [e,q.mul,q.sub,
    q.tri_moment (x := 0) (w := 1/4) (by norm_num) le_rfl (by norm_num)
      (Subset.trans subset_union_left hc),
    q.tri_moment (x := 1/2) (w := 1/4) (by norm_num) (by norm_num) (by norm_num)
      (Subset.trans subset_union_right hc)]
  norm_num

def bothCuts (x w : ℝ) := cuts x w ∪ cuts (1-x-2*w) w

theorem reflected_lip (x w u v : ℝ) : |reflected x w v - reflected x w u| ≤ 2 * |v-u| := by
  have h := abs_le.mp (tri_lip x w u v)
  have k := abs_le.mp (tri_lip (1-x-2*w) w u v)
  unfold reflected
  exact abs_le.mpr ⟨by linarith only [h.1,k.1],by linarith only [h.2,k.2]⟩

theorem reflected_moments {S : Finset ℝ} (q : Rule S) {x w : ℝ}
    (hw : 0 < w) (hx : 0 ≤ x) (h1 : x + 2*w ≤ 1/2) (hc : bothCuts x w ⊆ S) :
    q.val (fun t => (1-2*t)*reflected x w t) = 0 ∧
    q.val (fun t => reflected x w t ^ 2) = 4*w^3/3 := by
  have ha : x + 2*w ≤ 1 := by linarith
  have hb : 0 ≤ 1-x-2*w := by linarith
  have hd : 1-x-2*w + 2*w ≤ 1 := by linarith
  have left : cuts x w ⊆ S := Subset.trans subset_union_left hc
  have right : cuts (1-x-2*w) w ⊆ S := Subset.trans subset_union_right hc
  constructor
  · simp only [reflected,mul_add,q.add,q.tri_moment hw hx ha left,q.tri_moment hw hb hd right]
    ring
  · simp only [reflected_sq h1,q.add,q.tri_sq hw hx ha left,q.tri_sq hw hb hd right]
    ring

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The two moments are requested against any common rule with the registered
    cuts, so more cuts (such as row midpoints) can be added after the fact. -/
structure Signal (τ : E → E) where
  G : E → ℝ → ℝ
  knots : Finset ℝ
  K : ℝ
  nonneg : 0 ≤ K
  ends : ∀ a, G a 0 = 0 ∧ G a 1 = 0
  lip : ∀ a u v, |G a v - G a u| ≤ K * |v-u|
  even : ∀ a, G (τ a) = G a
  zero : ∀ t, ∑ a, G a t = 0
  first : ∀ {S : Finset ℝ} (q : Rule S), knots ⊆ S → ∀ a,
    q.val (fun t => (1-2*t)*G a t) = 0
  gram : ∀ {S : Finset ℝ} (q : Rule S), knots ⊆ S → ∀ a c,
    q.val (fun t => G a t * G c t) = projection τ a c / 3

theorem Signal.bound {τ : E → E} (f : Signal τ) (a : E) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    |f.G a t| ≤ f.K := by
  have e := f.lip a 0 t
  rw [(f.ends a).1,sub_zero,sub_zero,abs_of_nonneg lo] at e
  exact e.trans (mul_le_of_le_one_right f.nonneg hi)

end LatinCalibration
end
