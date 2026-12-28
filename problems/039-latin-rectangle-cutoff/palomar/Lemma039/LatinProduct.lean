module

public import Lemma039.LatinMoments

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {S : Finset ℝ} {E : Type*} [Fintype E] {m p : ℕ} [Fact p.Prime]

def dev (p : ℕ) [Fact p.Prime] (z : E → H m) (g : E → ℝ → ℝ)
    (b : H m) (a : E) (t : ℝ) := cdf p z g b a t - t

theorem dev_eq (p : ℕ) [Fact p.Prime] (z : E → H m) (g : E → ℝ → ℝ)
    (b : H m) (a : E) (t : ℝ) :
    dev p z g b a t = sMean (p := p) (fun s => hit (mid z g b a s) t - t) := by
  rw [sMean_sub,sMean_const]
  rfl

theorem exists_rule_for (S₀ : Finset ℝ) (p : ℕ) [Fact p.Prime]
    (z : E → H m) (g : E → ℝ → ℝ) (b : H m) :
    ∃ (S : Finset ℝ) (_ : Rule S), S₀ ⊆ S ∧ 0 ∈ S ∧
      ∀ (a : E) (s : ZMod p), mid z g b a s ∈ S := by
  let A := univ.image (fun i : E × ZMod p => mid z g b i.1 i.2)
  let W := insert 0 (S₀ ∪ A)
  obtain ⟨q⟩ := rule_exists W
  exact ⟨W, q, fun _ ht => mem_insert_of_mem (mem_union_left _ ht),
    mem_insert_self _ _, fun a s => mem_insert_of_mem <|
      mem_union_right _ (mem_image.mpr ⟨(a,s),mem_univ _,rfl⟩)⟩

variable [Nonempty E]

theorem first_cost (q : Rule S) (s0 : 0 ∈ S) (z : E → H m) (g : E → ℝ → ℝ)
    (b : H m) (a : E) (ha : ∀ s : ZMod p, mid z g b a s ∈ S) :
    q.val (fun t => (1-2*t) * dev p z g b a t) = cost p z g b a := by
  simp only [dev_eq,← sMean_mul,q.mean]
  apply congrArg (sMean (p := p))
  funext s
  have hu := mid_unit z g b a s
  exact q.linear_cost s0 (ha s) hu.1 hu.2

/-- Independence of the two residues is used at fixed g. -/
theorem second_cost (q : Rule S) (s0 : 0 ∈ S) (z : E → H m) (g : E → ℝ → ℝ)
    (b : H m) (a c : E)
    (ha : ∀ s : ZMod p, mid z g b a s ∈ S)
    (hc : ∀ s : ZMod p, mid z g b c s ∈ S) :
    2 * q.val (fun t => dev p z g b a t * dev p z g b c t) =
      1/3 + cost p z g b a + cost p z g b c - squareMean (p := p) (midDist z g a c b) := by
  let X (s : ZMod p) := mid z g b a s
  let Y (s : ZMod p) := mid z g b c s
  have e (t : ℝ) :
      dev p z g b a t * dev p z g b c t =
        sMean (fun s => sMean (fun r => (hit (X s) t-t)*(hit (Y r) t-t))) := by
    rw [dev_eq, dev_eq]
    simp only [sMean_mul, sMean_mul_right,X,Y]
  have pair (s r : ZMod p) := q.product_cost s0 (ha s) (hc r)
    (mid_unit z g b a s) (mid_unit z g b c r)
  simp only [e,q.mean,← sMean_mul,X,Y,pair]
  simp only [sMean_sub,sMean_add,sMean_const]
  unfold cost
  rw [← nested]
  simp only [sMean_sub,sMean_const]
  rfl

end LatinCalibration
end
