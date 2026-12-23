module

public import Lemma030.Packing
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
Discrete refinements at the sizes where the general estimate loses a
whole residue. These are inequalities in small integers, independent of
the ambient order or the elements of the input set.
-/

namespace Reflection
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset G}

lemma potentials (h : Free B) (h2 : Double G) (h3 : Triple G) (w v : ℕ → ℕ)
    (hw : w 0 = 0) (hv : v 0 = 0) (k : ℕ)
    (hi : ∀ x y z : ℕ, 2*x ≤ B.card → 2*y ≤ B.card → 2*z ≤ B.card →
      2*(x+y) ≤ B.card+z → k*(x*y) ≤ w x + w y + v z) :
    k * E B ≤ ∑ d ∈ D B, (2*w (r B d) + v (r B d)) := by
  have hy := change_scale B w hw (fun d => d+d) h2 (zero_add _)
  have hz := change_scale B v hv (fun d => d+d+d) h3 (by simp)
  have ht : ∀ d ∈ D B, k*(r B d*r B (d+d)) ≤
      w (r B d) + w (r B (d+d)) + v (r B (d+d+d)) := by
    intro d hd
    have hn := (mem_D.mp hd).1
    exact hi _ _ _ (half h hn) (half h (h2.nonzero hn)) (half h (h3.nonzero hn))
      (chain h hn (h2.nonzero hn))
  have hs := sum_le_sum ht
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at hs
  rw [E, sum_add_distrib, ← mul_sum]
  omega

lemma five (h : Free B) (h2 : Double G) (h3 : Triple G) (hn : B.card = 5) :
    10 ≤ (off B).card := by
  have hx : X B ≤ B.card*6 := pack_bound h (K := 3) (by omega) (by omega)
  unfold X at hx
  have he := potentials h h2 h3 (fun x => x^2+x) (fun _ => 0) rfl rfl 4 (by
    rw [hn]
    intro x y z hx hy hz hc
    have hx' : x ≤ 2 := by omega
    have hy' : y ≤ 2 := by omega
    interval_cases x <;> interval_cases y <;> omega)
  simp only [add_zero, ← mul_sum, sum_add_distrib, r_mass] at he
  have hm : mass B = 20 := by rw [mass,hn]
  have hd := discrete h 2
  omega

private def w7 (x : ℕ) := [0,1,4,5][x]?.getD 0
private def v7 (x : ℕ) := if x = 3 then 3 else 0
private def w7' (x : ℕ) := [0,3,4,3][x]?.getD 0
private def v7' (x : ℕ) := if x = 3 then 5 else 0

private lemma check_seven :
    ∀ x y z : Fin 4, 2*(x.val+y.val) ≤ 7+z.val →
      2*(x.val*y.val) ≤ w7 x + w7 y + v7 z ∧
      2*(x.val*y.val) ≤ w7' x + w7' y + v7' z := by decide

lemma seven_bounds (h : Free B) (h2 : Double G) (h3 : Triple G) (hn : B.card = 7) :
    ∃ m : ℕ, 6*E B + 5*m ≤ X B + 10*mass B ∧
      6*E B + X B ≤ 14*mass B + 5*m := by
  have hpair : ∀ x y z : ℕ, 2*x ≤ B.card → 2*y ≤ B.card → 2*z ≤ B.card →
      2*(x+y) ≤ B.card+z →
      2*(x*y) ≤ w7 x + w7 y + v7 z ∧ 2*(x*y) ≤ w7' x + w7' y + v7' z := by
    rw [hn]
    intro x y z hx hy hz hc
    exact check_seven ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ hc
  have hu := potentials h h2 h3 w7 v7 rfl rfl 2 (fun x y z a b c d => (hpair x y z a b c d).1)
  have hl := potentials h h2 h3 w7' v7' rfl rfl 2 (fun x y z a b c d => (hpair x y z a b c d).2)
  simp only [sum_add_distrib, ← mul_sum] at hu hl
  let i := fun x : ℕ => if x = 1 then 1 else 0
  have hs : ∀ d ∈ D B, r B d ≤ 3 := by
    intro d hd
    have := half h (mem_D.mp hd).1
    omega
  unfold X
  refine ⟨∑ d ∈ D B, i (r B d), ?_, ?_⟩
  · have ha : ∀ x : ℕ, x ≤ 3 →
        3*(2*w7 x + v7 x) + 5*i x = x^2 + 10*x := by
      intro x hx
      interval_cases x <;> rfl
    have hb := sum_congr (s₁ := D B) rfl (fun d hd => ha _ (hs d hd))
    simp only [sum_add_distrib, ← mul_sum, r_mass] at hb
    omega
  · have ha : ∀ x : ℕ, x ≤ 3 →
        3*(2*w7' x + v7' x) + x^2 = 14*x + 5*i x := by
      intro x hx
      interval_cases x <;> rfl
    have hb := sum_congr (s₁ := D B) rfl (fun d hd => ha _ (hs d hd))
    simp only [sum_add_distrib, ← mul_sum, r_mass] at hb
    omega

lemma seven (h : Free B) (h2 : Double G) (h3 : Triple G) (hn : B.card = 7) :
    14 ≤ (off B).card := by
  obtain ⟨m,hp,hq⟩ := seven_bounds h h2 h3 hn
  have hm : mass B = 42 := by rw [mass,hn]
  have hd := discrete h 2
  omega

private def w8 (x : ℕ) := 5*x - (if x = 4 then 3 else 0)
private def v8 (x : ℕ) := if x = 4 then 6 else 0

private lemma check_eight :
    ∀ x y z : Fin 5, 2*(x.val+y.val) ≤ 8+z.val →
      4*(x.val*y.val) ≤ w8 x + w8 y + v8 z := by decide

lemma eight (h : Free B) (h2 : Double G) (h3 : Triple G) (hn : B.card = 8) :
    17 ≤ (off B).card := by
  have hh := potentials h h2 h3 w8 v8 rfl rfl 4 (by
    rw [hn]
    intro x y z hx hy hz hc
    exact check_eight ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ hc)
  have hw : ∀ x : ℕ, 2*w8 x + v8 x = 10*x := by
    intro x
    unfold w8 v8
    split <;> omega
  simp only [hw, ← mul_sum, r_mass] at hh
  have hm : mass B = 56 := by rw [mass,hn]
  have hd := discrete h 3
  omega

end Reflection
