import LatinBridge
import LatinCalibration
import LatinTieCase
import LatinMarginCase
import Mathlib.Data.Nat.Prime.Infinite

open Finset LatinPhase
noncomputable section
namespace LatinCalibration.Checks

/-- The two classes of a single swapped pair have zero-dimensional even
    centered space. Every probe then vanishes, irrespective of its sign. -/
theorem one_orbit (N : ℝ) (i : Bool × Bool) : probe Bool.not N i = 0 := by
  apply trivial_probes (fun x => Bool.not_not x)
  intro u he hz
  have e := he true
  change u false = u true at e
  rw [Fintype.sum_bool,e] at hz
  funext b
  change u b = 0
  cases b <;> linarith only [e,hz]

theorem singleton (N : ℝ) (i : Unit × Bool) : probe id N i = 0 := by
  apply trivial_probes (fun _ => rfl)
  intro u _ hz
  funext x
  cases x
  simpa using hz

/-- Repeated phases are allowed. The large-width hypothesis really is
    satisfiable for a system with a nonzero projection. -/
theorem live_input :
    ∃ (p : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩; cutoff Bool ≤ width p ∧
      Literal.Pairwise p (id : Bool → Bool) (fun _ => (0 : H 2)) (maps p id) := by
  obtain ⟨p,hp,pri⟩ := Nat.exists_infinite_primes ((2 * (K Bool + 32 * N Bool))^2 + 1)
  let _ : Fact p.Prime := ⟨pri⟩
  have h : (2 * (K Bool + 32 * N Bool))^2 ≤ p-1 := by omega
  exact ⟨p,pri,(size_iff Bool p).mp h,
    (original (τ := id) (fun _ => rfl) (fun _ => (0 : H 2)) (fun _ => (neg_zero).symm) h).2⟩

/-- The physical sensitivity test at p = 5 sits below the uniform threshold. -/
theorem small_width : width 5 < cutoff Bool := by
  norm_num [width,cutoff,scale,lipK,root,marginN,Fintype.card_bool]

theorem checked : Literal.Contract.{0} := literal

end LatinCalibration.Checks
end
