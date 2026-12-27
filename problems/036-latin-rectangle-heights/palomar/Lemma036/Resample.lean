module

public import Lemma036.Average

@[expose] public section

open Finset
namespace LatinGrid
variable {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι]

def rotateAt (i : ι) : Equiv.Perm (α × (ι → α)) :=
  let f (t : α × (ι → α)) := (t.2 i, Function.update t.2 i t.1)
  have h : Function.Involutive f := by
    rintro ⟨a,p⟩
    simp [f]
  ⟨f,f,h,h⟩

omit [Nonempty α] in
theorem ave_perm (e : Equiv.Perm α) (f : α → ℚ) : avg f = avg (fun a => f (e a)) := by
  unfold avg
  rw [Equiv.sum_comp e f]

theorem resample (i : ι) (f : (ι → α) → ℚ) :
    avg f = avg (fun a => avg fun g => f (Function.update g i a)) := by
  have h := ave_perm (rotateAt (α := α) i) (fun p => f p.2)
  rw [ave_prod,ave_prod] at h
  change avg (fun _ : α => avg f) = _ at h
  rw [ave_const] at h
  exact h

theorem resample_two (i j : ι) (f : (ι → α) → ℚ) :
    avg f = avg (fun a => avg (fun b => avg fun g =>
      f (Function.update (Function.update g j b) i a))) := by
  rw [resample i]
  apply congrArg avg
  funext a
  exact resample j _

theorem ave_at (i : ι) (f : α → ℚ) :
    avg (fun p : ι → α => f (p i)) = avg f := by
  rw [resample i]
  simp only [Function.update_self, ave_const]

theorem ave_pair {i j : ι} (hij : i ≠ j) (f : α → α → ℚ) :
    avg (fun p : ι → α => f (p i) (p j)) = avg (fun a => avg (f a)) := by
  rw [resample_two i j]
  simp only [Function.update_self, Function.update_of_ne (Ne.symm hij), ave_const]

theorem ave_mix {i j : ι} (hij : i ≠ j) (f g : α → ℚ) :
    avg (fun p : ι → α => f (p i) * g (p j)) = avg f * avg g := by
  rw [ave_pair hij (fun a b => f a * g b)]
  simp only [ave_mul]
  simp_rw [mul_comm _ (avg g)]
  exact ave_mul _ _

theorem indep_sq (s : Finset ι) (g : ι → α → ℚ)
    (hg : ∀ i ∈ s, avg (g i) = 0) :
    avg (fun p : ι → α => (∑ i ∈ s, g i (p i))^2) =
      ∑ i ∈ s, avg (fun a => g i a ^ 2) := by
  simp only [sq, sum_mul, mul_sum, ave_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem i hi]
  · exact ave_at i (fun a => g i a * g i a)
  · intro j _ hji
    rw [ave_mix hji (g j) (g i), hg i hi, mul_zero]

theorem center_zero (f : α → ℚ) : avg (fun a => f a - avg f) = 0 := by
  rw [ave_sub, ave_const, sub_self]

theorem indep_var (s : Finset ι) (f : ι → α → ℚ) :
    avg (fun p : ι → α => (∑ i ∈ s, (f i (p i) - avg (f i)))^2) =
      ∑ i ∈ s, variance (f i) :=
  indep_sq s (fun i a => f i a - avg (f i)) (fun _ _ => center_zero _)

end LatinGrid
