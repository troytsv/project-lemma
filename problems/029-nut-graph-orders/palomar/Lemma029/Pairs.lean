module

public import Lemma029.Relations

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

variable {n : ℕ}

abbrev Pair (n : ℕ) := {p : Finset (Fin n) // p.card = 2}

def edge (i j : Fin n) (h : i ≠ j) : Pair n := ⟨{i,j},by simp [h]⟩

theorem cardPair (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by simp [Pair]

theorem shape (p : Pair n) : ∃ i j, ∃ h : i ≠ j, p = edge i j h := by
  obtain ⟨i,j,h,e⟩ := card_eq_two.mp p.property
  exact ⟨i,j,h,Subtype.ext e⟩

@[simp] theorem inside {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    k ∈ (edge i j h).val ↔ k=i ∨ k=j := by simp [edge]

theorem starts {p : Pair n} {i : Fin n} (m : i ∈ p.val) :
    ∃ j, ∃ h : i ≠ j, p = edge i j h := by
  obtain ⟨j,k,h,rfl⟩ := shape p
  rcases (inside h i).mp m with rfl|rfl
  · exact ⟨k,h,rfl⟩
  · exact ⟨j,h.symm,Subtype.ext (pair_comm j i)⟩

theorem same {p : Pair n} {i j : Fin n} (h : i≠j) (hi : i ∈ p.val) (hj : j ∈ p.val) :
    p = edge i j h := by
  obtain ⟨k,g,rfl⟩ := starts hi
  have := ((inside g j).mp hj).resolve_left h.symm
  subst k; rfl

def touch : Rel (Pair n) := fun p q => p ≠ q ∧ ∃ i, i ∈ p.val ∧ i ∈ q.val
def apart : Rel (Pair n) := fun p q => ¬∃ i, i ∈ p.val ∧ i ∈ q.val

theorem incident {p q : Pair n} (h : touch p q) :
    ∃ i j k, ∃ a : i ≠ j, ∃ b : i ≠ k, j ≠ k ∧ p = edge i j a ∧ q = edge i k b := by
  obtain ⟨ne,i,hi,hj⟩ := h
  obtain ⟨j,a,rfl⟩ := starts hi
  obtain ⟨k,b,rfl⟩ := starts hj
  exact ⟨i,j,k,a,b,fun e => ne (by subst k; rfl),rfl,rfl⟩

def starSum (g : Pair n → ℝ) (i : Fin n) := ∑ p, if i ∈ p.val then g p else 0
def ends (f : Fin n → ℝ) (p : Pair n) := ∑ i, if i ∈ p.val then f i else 0

theorem endsEdge (f : Fin n → ℝ) {i j : Fin n} (h : i≠j) :
    ends f (edge i j h) = f i + f j := by
  rw [ends,← sum_filter]
  have e : univ.filter (· ∈ (edge i j h).val) = (edge i j h).val := by ext; simp
  rw [e]
  simp [edge,h]

theorem endsConst (c : ℝ) (p : Pair n) : ends (fun _ => c) p = 2*c := by
  obtain ⟨i,j,h,rfl⟩ := shape p
  rw [endsEdge,two_mul]

theorem starFormula (g : Pair n → ℝ) (i : Fin n) :
    starSum g i = ∑ j, if h : i ≠ j then g (edge i j h) else 0 := by
  unfold starSum
  rw [← sum_filter]
  symm
  apply sum_bij_ne_zero (fun j _ m => edge i j (by by_contra e; simp [e] at m))
  · intro j _ m; simp
  · intro j _ mj k _ mk e
    have h : i ≠ j := by by_contra a; simp [a] at mj
    have b : j ∈ (edge i j h).val := by simp
    rw [e,inside] at b
    exact b.resolve_left h.symm
  · intro p m nz
    obtain ⟨j,h,rfl⟩ := starts (mem_filter.mp m).2
    exact ⟨j,mem_univ _,by simpa [h] using nz,rfl⟩
  · intro j _ m; exact dite_eq_left (show i ≠ j by by_contra e; simp [e] at m)

theorem starConst (c : ℝ) (i : Fin n) : starSum (fun _ => c) i = (n-1:ℝ)*c := by
  rw [starFormula]
  simp only [dite_eq_ite]
  trans row (clique (Fin n)) (fun _ => c) i
  · apply sum_congr rfl; intro j _; by_cases h : i=j <;> simp [clique,h]
  rw [cliqueRow]; simp; ring

theorem starEnds (f : Fin n → ℝ) (i : Fin n) :
    starSum (ends f) i = (n-2:ℝ)*f i + ∑ j, f j := by
  rw [starFormula]
  simp only [endsEdge,dite_eq_ite]
  trans row (clique (Fin n)) (fun j => f i + f j) i
  · apply sum_congr rfl; intro j _; by_cases h : i=j <;> simp [clique,h]
  rw [cliqueRow,sum_add_distrib]; simp; ring

theorem doubleStar (g : Pair n → ℝ) (p : Pair n) :
    ends (starSum g) p = row touch g p + 2*g p := by
  obtain ⟨i,j,h,rfl⟩ := shape p
  rw [endsEdge,starSum,starSum,row,← Fintype.sum_ite_eq (edge i j h) g,
    mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  by_cases e : edge i j h=q
  · subst q; simp [touch]; ring
  have b : ¬(i ∈ q.val ∧ j ∈ q.val) := fun m => e (same h m.1 m.2).symm
  have s : touch (edge i j h) q ↔ i ∈ q.val ∨ j ∈ q.val := by
    simp [touch,e,or_and_right,exists_or]
  rw [s,ite_eq_right e]
  by_cases a : i ∈ q.val <;> by_cases c : j ∈ q.val <;> simp_all

theorem apartRow (g : Pair n → ℝ) (p : Pair n) :
    row apart g p = (∑ q, g q) - ends (starSum g) p + g p := by
  rw [doubleStar]
  have e : (∑ q, g q) = row apart g p + row touch g p + g p := by
    conv_rhs => rhs; rw [← Fintype.sum_ite_eq p g]
    rw [row,row,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl; intro q _
    by_cases h : p=q
    · subst q; obtain ⟨i,j,h,rfl⟩ := shape p
      have k : ∃ i', i' ∈ (edge i j h).val ∧ i' ∈ (edge i j h).val := ⟨i,by simp⟩
      simp only [apart,touch,k,not_true_eq_false,ne_eq,ite_false,ite_true,zero_add,false_and]
    · by_cases k : ∃ i, i ∈ p.val ∧ i ∈ q.val <;> simp only [apart,touch,h,k,ne_eq,
        not_true_eq_false,not_false_eq_true,ite_true,ite_false,zero_add,add_zero,true_and]
  linarith

theorem starLinear (a b : ℝ) (f g : Pair n → ℝ) (i : Fin n) :
    starSum (fun p => a*f p + b*g p) i = a*starSum f i + b*starSum g i := by
  simp only [starSum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  split <;> simp

end NutInc
