module

public import Lemma029.Geometry
public import Lemma029.Layer
public import Lemma029.Cycle
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace Nut19
open Finset
open scoped BigOperators Matrix
noncomputable section
open Classical

def contribution (p : Prop) (v : ℝ) : ℝ := if p then v else 0
@[simp] theorem contribution_true (v : ℝ) : contribution True v = v := by simp [contribution]
@[simp] theorem contribution_false (v : ℝ) : contribution False v = 0 := by simp [contribution]

def mass {n : ℕ} [NeZero n] (f : V n → ℝ) (u : V n) : ℝ :=
  ∑ v, contribution ((graph n).Adj u v) (f v)

def adjacency {n : ℕ} : Matrix (V n) (V n) ℝ :=
  fun u v => if (graph n).Adj u v then 1 else 0

theorem matrix_mass {n : ℕ} [NeZero n] (f : V n → ℝ) (u : V n) :
    (adjacency *ᵥ f) u = mass f u := by
  simp [mass, Matrix.mulVec, dotProduct, adjacency, contribution, ite_mul]

private theorem near_sum {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : ZMod n) (f : ZMod n → ℝ) :
    (∑ j, if near i j then f j else 0) = f (i-1)+f (i+1) := by
  have h2 : (2 : ZMod n) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod n) = 0
    rw [ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hne : i-1 ≠ i+1 := fun h => h2 (by linear_combination -h)
  have hmk (j : ZMod n) : (if near i j then f j else 0) =
      (if j=i-1 then f j else 0) + (if j=i+1 then f j else 0) := by
    have h : near i j ↔ j=i-1 ∨ j=i+1 := by
      unfold near
      constructor
      · rintro (e|e)
        · exact Or.inr e
        · exact Or.inl (by linear_combination -e)
      · rintro (e|e)
        · exact Or.inr (by linear_combination -e)
        · exact Or.inl e
    by_cases hm : j=i-1 <;> by_cases hp : j=i+1 <;> simp_all
  simp_rw [hmk]
  rw [sum_add_distrib]
  simp

private theorem layer_sum {n : ℕ} [NeZero n] (hn : 3 ≤ n) {β : Type} [Fintype β]
    (i : ZMod n) (p : β → Prop) (f : ZMod n → β → ℝ) :
    (∑ j, ∑ b, contribution (near i j ∧ p b) (f j b)) =
    ∑ b, contribution (p b) (f (i-1) b + f (i+1) b) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases hb : p b
  · simp only [hb, and_true, contribution_true]
    exact near_sum hn i _
  · simp [hb]

private theorem cross_sum {n : ℕ} [NeZero n] {β : Type} [Fintype β]
    (i : ZMod n) (f : ZMod n → β → ℝ) :
    (∑ j, ∑ b, contribution (i=j) (f j b)) = ∑ b, f i b := by
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single i]
  · simp [contribution]
  · intro j _ hj
    simp [contribution, Ne.symm hj]
  · simp

private theorem clique_sum (a : Fin 3) (f : Fin 3 → ℝ) :
    (∑ b, contribution (a≠b) (f b)) = tri f - f a := by
  fin_cases a <;> norm_num [Fin.sum_univ_succ,tri,contribution] <;> ring

private theorem rook_sum (u v : Fin 4) (f : Fin 4 × Fin 4 → ℝ) :
    (∑ b, contribution (rook (u,v) b) (f b)) =
    rowS (fun i j => f (i,j)) u + colS (fun i j => f (i,j)) v - 2*f (u,v) := by
  fin_cases u <;> fin_cases v <;>
    norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,rowS,colS,rook,contribution] <;> ring

def leftFn {n : ℕ} (f : V n → ℝ) (i : ZMod n) (u : Fin 3) := f (i,.inl u)
def rightFn {n : ℕ} (f : V n → ℝ) (i : ZMod n) (u v : Fin 4) := f (i,.inr (u,v))

theorem mass_left {n : ℕ} [NeZero n] (hn : 3 ≤ n) (f : V n → ℝ) (i : ZMod n) (u : Fin 3) :
    mass f (i,.inl u) = tri (nearL (leftFn f) i) - nearL (leftFn f) i u + totalS (rightFn f i) := by
  unfold mass
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  rw [sum_add_distrib]
  simp only [graph, adj]
  rw [layer_sum hn, cross_sum, clique_sum]
  simp [nearL,around,leftFn,rightFn,totalS,rowS,tri,Fintype.sum_prod_type,Fin.sum_univ_succ]
  ring

theorem mass_right {n : ℕ} [NeZero n] (hn : 3 ≤ n) (f : V n → ℝ) (i : ZMod n) (u v : Fin 4) :
    mass f (i,.inr (u,v)) = rowS (nearR (rightFn f) i) u + colS (nearR (rightFn f) i) v -
    2 * nearR (rightFn f) i u v + tri (leftFn f i) := by
  unfold mass
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  rw [sum_add_distrib]
  simp only [graph, adj]
  rw [cross_sum,layer_sum hn,rook_sum]
  simp [nearR,around,leftFn,rightFn,tri,rowS,colS,Fin.sum_univ_succ]
  ring


def profile {n : ℕ} (v : V n) : ℝ :=
  match v.2 with
  | .inl _ => -4
  | .inr _ => 1

theorem kernel_shape {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ho : Odd n) (f : V n → ℝ) :
    (∀ v, mass f v = 0) ↔ ∃ c : ℝ, ∀ v, f v = c * profile v := by
  constructor
  · intro h
    have eqs : equations (leftFn f) (rightFn f) :=
      ⟨fun i a => (mass_left hn f i a).symm.trans (h _),
       fun i u v => (mass_right hn f i u v).symm.trans (h _)⟩
    obtain ⟨c,hL,hR⟩ := solve_equations
      (fun g h => odd_cycle_zero ho g h) (fun g h => odd_cycle_constant ho g h) eqs
    refine ⟨c, ?_⟩
    rintro ⟨i, a | ⟨u,v⟩⟩
    · change leftFn f i a = c * (-4)
      rw [hL]
      ring
    · change rightFn f i u v = c * 1
      rw [hR, mul_one]
  · rintro ⟨c,hf⟩
    rintro ⟨i, a | ⟨u,v⟩⟩
    · rw [mass_left hn]
      simp [nearL, around, leftFn, rightFn, hf, profile, tri, totalS, rowS]
      ring
    · rw [mass_right hn]
      simp [nearR, around, leftFn, rightFn, hf, profile, tri, rowS, colS]
      ring

theorem profile_nonzero {n : ℕ} (v : V n) : profile v ≠ 0 := by
  rcases v with ⟨i, a | b⟩ <;> norm_num [profile]

end
end Nut19
