import PhysicalDeletion
import ChartControls

namespace NoWrap

open Finset Modular019

private theorem cast_inj_on_interval {p : ℕ} {S : Finset ℤ} {lo hi : ℤ}
    (hwidth : hi - lo < (p : ℤ)) (hS : ∀ n ∈ S, lo ≤ n ∧ n ≤ hi) :
    Set.InjOn (fun z : ℤ => (z : ZMod p)) (S : Set ℤ) := by
  intro a ha b hb he
  obtain ⟨ha₁, ha₂⟩ := hS a ha
  obtain ⟨hb₁, hb₂⟩ := hS b hb
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp he
  have habs : (b - a).natAbs < p := by
    rcases Int.natAbs_eq (b - a) with h | h <;> omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using habs)
  omega

theorem card_eq {p : ℕ} {M : Finset ℤ} (hp : 27 < p)
    (hM : ∀ n ∈ M, 0 ≤ n ∧ n ≤ 27) :
    (M.image (fun z : ℤ => (z : ZMod p))).card = M.card :=
  Finset.card_image_of_injOn
    (cast_inj_on_interval (lo := 0) (hi := 27) (by omega) hM)

theorem integer_free {p : ℕ} {M : Finset ℤ} (hp : 27 < p)
    (hM : ∀ n ∈ M, 0 ≤ n ∧ n ≤ 27)
    (hf : ProgressionFree (M.image (fun z : ℤ => (z : ZMod p)))) :
    ProgressionFree M := by
  intro a ha b hb c hc he
  have hcast (z : ℤ) (hz : z ∈ M) :
      (z : ZMod p) ∈ M.image (fun n : ℤ => (n : ZMod p)) :=
    mem_image_of_mem _ hz
  have hmid : (a : ZMod p) + (c : ZMod p) = 2 * (b : ZMod p) := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) he
  have h := hf _ (hcast a ha) _ (hcast b hb) _ (hcast c hc) hmid
  exact cast_inj_on_interval (p := p) (lo := 0) (hi := 27) (by omega) hM ha hb h

theorem reflections_image (p : ℕ) (M : Finset ℤ) :
    reflections (M.image (fun z : ℤ => (z : ZMod p))) =
      (reflections M).image (fun z : ℤ => (z : ZMod p)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, he⟩ := mem_reflections.mp hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨2 * a - b, mem_reflections.mpr ⟨a, ha, b, hb, rfl⟩, by simpa using he⟩
  · intro hz
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_reflections.mp hn
    exact mem_reflections.mpr
      ⟨(a : ZMod p), mem_image_of_mem _ ha, (b : ZMod p), mem_image_of_mem _ hb, by simp⟩

theorem reflection_eq {p : ℕ} {M : Finset ℤ} (hp : 81 < p)
    (hM : ∀ n ∈ M, 0 ≤ n ∧ n ≤ 27) :
    (reflections (M.image (fun z : ℤ => (z : ZMod p)))).card = (reflections M).card := by
  have hbounds : ∀ n ∈ reflections M, -27 ≤ n ∧ n ≤ 54 := by
    intro n hn
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_reflections.mp hn
    obtain ⟨ha₁, ha₂⟩ := hM a ha
    obtain ⟨hb₁, hb₂⟩ := hM b hb
    omega
  rw [reflections_image]
  exact Finset.card_image_of_injOn
    (cast_inj_on_interval (lo := -27) (hi := 54) (by omega) hbounds)

theorem negative_29 :
    let M : Finset ℤ := {0, 1, 3, 7, 10}
    (∀ n ∈ M, 0 ≤ n ∧ n ≤ 27) ∧
      (reflections (M.image (fun z : ℤ => (z : ZMod 29)))).card = 21 ∧
      (reflections M).card = 22 := by
  dsimp only
  refine ⟨by decide +kernel, ?_, ChartControls.integer_7_10.2.2⟩
  have hcast :
      ({0, 1, 3, 7, 10} : Finset ℤ).image (fun z : ℤ => (z : ZMod 29)) =
        ChartPhys.physical (7 : ZMod 29) 10 := by
    decide +kernel
  rw [hcast]
  exact ChartControls.modular_29_7_10.2.2

#print axioms card_eq
#print axioms integer_free
#print axioms reflection_eq
#print axioms negative_29

end NoWrap
