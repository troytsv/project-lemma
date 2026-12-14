module

public import FivePoint004.FiveLinearCertificate
public import FivePoint004.Specification
public import Mathlib.Tactic

@[expose] public section

namespace FivePoint

open LinearCertificate

def sharedPoints : Fin 5 → Row :=
  ![⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨3, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]

def disjointPoints : Fin 5 → Row :=
  ![⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨2, 1, 0⟩, ⟨0, 0, 1⟩]

def NegShape (points : Fin 5 → Row) (r : Row) : Prop :=
  r = ⟨1, 0, 0⟩ ∨
    (∃ i j, i ≠ j ∧ r = sub (points i) (points j)) ∨
    ∃ i j k, i ≠ j ∧ r = sub (sub (add (points i) (points i)) (points j)) (points k)

def OutShape (points : Fin 5 → Row) (r : Row) : Prop :=
  ∃ i j, i ≠ j ∧ r = sub (add (points i) (points i)) (points j)

instance (points : Fin 5 → Row) (r : Row) : Decidable (NegShape points r) := by
  unfold NegShape
  infer_instance

instance (points : Fin 5 → Row) (r : Row) : Decidable (OutShape points r) := by
  unfold OutShape
  infer_instance

def pointSet {p : ℕ} (points : Fin 5 → Row) (x y : ZMod p) : Finset (ZMod p) :=
  Finset.univ.image (fun i => eval (points i) x y)

theorem shared_pointSet {p : ℕ} (x y : ZMod p) :
    pointSet sharedPoints x y = {0, 1, 3, x, y} := by
  ext z
  simp only [pointSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> norm_num [sharedPoints, eval]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by norm_num [sharedPoints, eval]⟩
    · exact ⟨1, by norm_num [sharedPoints, eval]⟩
    · exact ⟨2, by norm_num [sharedPoints, eval]⟩
    · exact ⟨3, by norm_num [sharedPoints, eval]⟩
    · exact ⟨4, by norm_num [sharedPoints, eval]⟩

theorem disjoint_pointSet {p : ℕ} (x y : ZMod p) :
    pointSet disjointPoints x y = {0, 1, x, x + 2, y} := by
  ext z
  simp only [pointSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> norm_num [disjointPoints, eval, add_comm 2 x]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by norm_num [disjointPoints, eval]⟩
    · exact ⟨1, by norm_num [disjointPoints, eval]⟩
    · exact ⟨2, by norm_num [disjointPoints, eval]⟩
    · exact ⟨3, by norm_num [disjointPoints, eval, add_comm 2 x]⟩
    · exact ⟨4, by norm_num [disjointPoints, eval]⟩

private theorem eval_point_mem {p : ℕ} (points : Fin 5 → Row) (x y : ZMod p) (i : Fin 5) :
    eval (points i) x y ∈ pointSet points x y :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem sound_for_template {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) (x y : ZMod p)
    (points : Fin 5 → Row) (S : Finset (ZMod p)) (neg out : List Row) (fuel : Nat) (cert : Cert)
    (hcard : (pointSet points x y).card = 5) (hfree : SparseSpec.progressionFree (pointSet points x y))
    (hreflect : ∀ a ∈ pointSet points x y, ∀ b ∈ pointSet points x y, a ≠ b → a + a - b ∈ S)
    (hneg : neg.all (fun r => decide (NegShape points r)) = true)
    (hout : out.all (fun r => decide (OutShape points r)) = true)
    (hvalid : valid fuel neg out [] cert = true) : 12 ≤ S.card := by
  have hinj : Function.Injective (fun i => eval (points i) x y) := by
    have hs : (pointSet points x y).card = (Finset.univ : Finset (Fin 5)).card := by
      simpa using hcard
    have hi := Finset.injOn_of_card_image_eq hs
    intro i j he
    exact hi (Finset.mem_univ i) (Finset.mem_univ j) he
  refine sound hp x y S neg out fuel [] cert ?_ ?_ (by simp) hvalid
  · intro r hr
    have hs : NegShape points r := of_decide_eq_true (List.all_eq_true.mp hneg r hr)
    rcases hs with rfl | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, rfl⟩
    · simp [eval]
    · rw [eval_sub]
      exact sub_ne_zero.mpr (fun he => hij (hinj he))
    · rw [eval_sub, eval_sub, eval_add]
      intro he
      let a := eval (points j) x y
      let b := eval (points i) x y
      let c := eval (points k) x y
      change b + b - a - c = 0 at he
      have hmid : a + c = b + b := by linear_combination -he
      have hab : a + (b - a) = b := by abel
      have hac : a + (b - a) + (b - a) = c := by
        calc
          _ = (b + b) - a := by abel
          _ = (a + c) - a := by rw [hmid]
          _ = c := by abel
      have hd := hfree a (eval_point_mem points x y j) (b - a)
        (hab.symm ▸ eval_point_mem points x y i) (hac.symm ▸ eval_point_mem points x y k)
      exact hij (hinj (sub_eq_zero.mp hd))
  · intro r hr
    have hs : OutShape points r := of_decide_eq_true (List.all_eq_true.mp hout r hr)
    obtain ⟨i, j, hij, rfl⟩ := hs
    rw [eval_sub, eval_add]
    exact hreflect _ (eval_point_mem points x y i) _ (eval_point_mem points x y j)
      (fun he => hij (hinj he))

end FivePoint
