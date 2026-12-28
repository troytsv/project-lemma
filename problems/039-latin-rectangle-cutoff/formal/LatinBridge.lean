import LatinLiteral
import LatinUniform

open Finset LatinPhase
noncomputable section
namespace LatinCalibration.Checks

universe u
variable {E : Type u} [Fintype E] {m p : ℕ} [NeZero m] [Fact p.Prime]

def J (E : Type*) [Fintype E] := Nat.sqrt (Fintype.card E - 1) + 1
def N (E : Type*) [Fintype E] := 15 * Fintype.card E
def K (E : Type*) [Fintype E] := 8 * Fintype.card E * J E ^ 3
def A (E : Type*) [Fintype E] := 14 + 32 * N E
def Price (E : Type*) [Fintype E] := 2 * A E * (2 * K E + A E) + 2
def MidPrice (E : Type*) [Fintype E] := 5 + K E * (K E + 32 * N E) + 32 * N E

omit [NeZero m] in
theorem raw_rank (z : E → H m) (g : E → ℝ → ℝ) (b : H m) (a : E) (s : ZMod p) :
    Literal.halfRank z g b a s = mid z g b a s := rfl

theorem size_iff (E : Type*) [Fintype E] (p : ℕ) [Fact p.Prime] :
    (2 * (K E + 32 * N E))^2 ≤ p-1 ↔ cutoff E ≤ width p := by
  rw [width_nat,← Nat.cast_le (α := ℝ)]
  unfold K N J cutoff scale lipK marginN root
  push_cast
  ring_nf

theorem price (E : Type*) [Fintype E] (p : ℕ) :
    (Price E:ℝ) * (1 / ((Nat.sqrt (p - 2) : ℝ) + 1)) / ((p:ℝ)-1) = bill E p := by
  unfold Price A K N J bill totalPrice crossPrice LatinCalibration.allowance lipK marginN root
    eps mesh width
  push_cast
  ring

theorem mid_price (E : Type*) [Fintype E] :
    (MidPrice E:ℝ) = midPrice (lipK E) (marginN E) := by
  unfold MidPrice K N J midPrice scale lipK marginN root
  push_cast
  ring

theorem midpoint_iff (p : ℕ) [Fact p.Prime] (z : E → H m)
    (G : E → ℝ → ℝ) (g : E × Bool → E → ℝ → ℝ) :
    Literal.Midpoint p z G g ↔
      ∀ (i : E × Bool) (b : H m), b ∈ L m → ∀ (a : E) (s : ZMod p), s ∈ LatinPhase.star p →
        |mid z (g i) b a s - (score (theta b (z a)) s -
          eps p * G a (score (theta b (z a)) s))| ≤ midPrice (lipK E) (marginN E) / width p := by
  rw [← mid_price]
  simp only [Literal.Midpoint,raw_rank,eps,mesh,Nat.cast_add,Nat.cast_one,MidPrice,K,N,J,score,width]

variable [DecidableEq E]

theorem pairwise_iff (p : ℕ) [Fact p.Prime] (τ : E → E) (z : E → H m)
    (g : E × Bool → E → ℝ → ℝ) :
    Literal.Pairwise p τ z g ↔
      ∃ μ : Law (E × Bool), ∀ a c, |calibrationError (p := p) τ a c (mixture μ z g a c)| ≤ bill E p := by
  rw [← price]
  constructor
  · rintro ⟨w,h0,h1,h⟩
    exact ⟨⟨w,h0,h1⟩,h⟩
  · rintro ⟨μ,h⟩
    exact ⟨μ.w,μ.nonneg,μ.sum_one,h⟩

variable [Nonempty E] {τ : E → E}

theorem original (ht : Function.Involutive τ) (z : E → H m)
    (neg : ∀ a, z (τ a) = -z a) (large : (2 * (K E + 32 * N E))^2 ≤ p-1) :
    Literal.Midpoint p z (waveSum τ (root E)) (maps p τ) ∧
      Literal.Pairwise p τ z (maps p τ) := by
  have hp := (size_iff E p).mp large
  obtain ⟨μ,_,_,h⟩ := main_law ht hp z neg
  exact ⟨(midpoint_iff p z _ _).mpr (fun i b _ a s _ => expansion ht hp z i b a s),
    (pairwise_iff p τ z _).mpr ⟨μ,h⟩⟩

theorem literal : Literal.Contract.{u} := by
  intro E _ _ _ m p _ _ τ z ht neg
  dsimp only
  intro h
  exact ⟨waveSum τ (root E), maps p τ,
    fun i => (choice_sym p ht (standard ht) (marginN E) z neg i).even, original ht z neg h⟩

end LatinCalibration.Checks
end
