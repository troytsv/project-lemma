module

public import Deletion019.AffineE

@[expose] public section

namespace SharedD
open Finset Score27Pilot Score27Pilot.E

def chart (K : Type) [Field K] [DecidableEq K] (T : List W) (x y : K) : Finset K :=
  (Finset.range 6).image (fun i => evalK K (T[i]?.getD (0, 0, 0)) x y)

def fitsRow (T : List W) (r s : W) (a d u v : ℤ) (xs : List ℕ) : Bool :=
  d != 0 && d.natAbs ≤ 18 && det r s != 0 && (det r s).natAbs ≤ 18 &&
    ev r u v d == 0 && ev s u v d == 0 &&
    xs.map (fun n : ℕ => (n : ℤ)) ==
      (List.range 6).map (fun i => a + ev (T[i]?.getD (0, 0, 0)) u v d)

private theorem cast_nonzero {K : Type} [Field K] (p : ℕ) [CharP K p]
    (hp : p = 0 ∨ 29 ≤ p) {n : ℤ} (hn : n ≠ 0) (hb : n.natAbs ≤ 18) : (n : K) ≠ 0 := by
  intro hz
  have h := (CharP.intCast_eq_zero_iff K p n).mp hz
  rcases hp with rfl | hp
  · exact hn (by simpa using h)
  · have hdvd : p ∣ n.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdvd
    omega

theorem fit_image {K : Type} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    (hp : p = 0 ∨ 29 ≤ p) {T : List W} {r s : W} {a d u v : ℤ} {xs : List ℕ} {x y : K}
    (hf : fitsRow T r s a d u v xs = true) (hr : evalK K r x y = 0)
    (hs : evalK K s x y = 0) :
    ∃ t k : K, k ≠ 0 ∧ points K xs = (chart K T x y).image (fun z => t + k * z) := by
  simp only [fitsRow, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨hd, hdb⟩, hdet⟩, hdetb⟩, her⟩, hes⟩, hxs⟩ := hf
  have hdK : (d : K) ≠ 0 := cast_nonzero p hp hd hdb
  have hdetK : (det r s : K) ≠ 0 := cast_nonzero p hp hdet hdetb
  have hrK := congrArg (fun n : ℤ => (n : K)) her
  have hsK := congrArg (fun n : ℤ => (n : K)) hes
  unfold det at hdetK
  unfold ev at hrK hsK
  unfold evalK at hr hs
  push_cast at hdetK hrK hsK
  have hu : (u : K) = (d : K) * x := by
    apply mul_left_cancel₀ hdetK
    linear_combination (s.2.1 : K) * hrK - (r.2.1 : K) * hsK -
      (d : K) * (s.2.1 : K) * hr + (d : K) * (r.2.1 : K) * hs
  have hv : (v : K) = (d : K) * y := by
    apply mul_left_cancel₀ hdetK
    linear_combination (r.1 : K) * hsK - (s.1 : K) * hrK -
      (d : K) * (r.1 : K) * hs + (d : K) * (s.1 : K) * hr
  have hcast := congrArg (List.map (fun n : ℤ => (n : K))) hxs
  simp only [List.map_map, Function.comp_def, Int.cast_natCast] at hcast
  have hlist : xs.map (fun n : ℕ => (n : K)) =
      (List.range 6).map (fun i => (a : K) + (d : K) * evalK K (T[i]?.getD (0, 0, 0)) x y) := by
    refine hcast.trans (List.map_congr_left fun i _ => ?_)
    simp only [ev, evalK, Int.cast_add, Int.cast_mul, hu, hv]
    ring
  refine ⟨(a : K), (d : K), hdK, ?_⟩
  ext z
  rw [mem_points, ← List.mem_map, hlist]
  simp only [List.mem_map, List.mem_range, chart, image_image, Function.comp_def, mem_image, mem_range]

#print axioms fit_image

end SharedD
