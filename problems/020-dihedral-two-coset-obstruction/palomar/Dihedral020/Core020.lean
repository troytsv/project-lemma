module

public import Mathlib.Tactic

@[expose] public section

namespace Two020
open Finset

abbrev G (p : ℕ) := ZMod (p*p)
abbrev q (p : ℕ) : G p →+* ZMod p := ZMod.castHom (dvd_mul_right p p) _

def fiber {p : ℕ} [NeZero p] (S : Finset (G p)) (j : ZMod p) : Finset (G p) :=
  S.filter (fun x => q p x = j)

def Mix {p : ℕ} (A B : Finset (G p)) : Prop :=
  ∀ z, ∃ x ∈ A, ∃ y ∈ B, x+y=z

def Rot {p : ℕ} (A B : Finset (G p)) : Prop :=
  ∀ z, (∃ x ∈ A, ∃ y ∈ A, x-y=z) ∨ (∃ x ∈ B, ∃ y ∈ B, x-y=z)

@[simp] theorem mem_fiber {p : ℕ} [NeZero p] {S : Finset (G p)} {j : ZMod p} {x : G p} :
    x ∈ fiber S j ↔ x ∈ S ∧ q p x = j := Finset.mem_filter

theorem sum_rows {p : ℕ} [NeZero p] (S : Finset (G p)) :
    (∑ j, (fiber S j).card) = S.card :=
  (Finset.card_eq_sum_card_fiberwise (f := q p) (t := univ) (fun _ _ => mem_univ _)).symm

theorem row_card {p : ℕ} [Fact p.Prime] (j : ZMod p) :
    (fiber (Finset.univ : Finset (G p)) j).card = p := by
  classical
  have equal (k : ZMod p) : (fiber (univ : Finset (G p)) k).card =
      (fiber (univ : Finset (G p)) j).card := by
    obtain ⟨c,hc⟩ := ZMod.castHom_surjective (dvd_mul_right p p) (j-k)
    change q p c = j-k at hc
    apply Finset.card_bij (fun x _ => x+c)
    · intro x hx
      have h := (mem_fiber.mp hx).2
      exact mem_fiber.mpr ⟨mem_univ _, by rw [map_add,h,hc]; abel⟩
    · intro x _ y _ h
      exact add_right_cancel h
    · intro y hy
      refine ⟨y-c, ?_, sub_add_cancel _ _⟩
      have h := (mem_fiber.mp hy).2
      exact mem_fiber.mpr ⟨mem_univ _, by rw [map_sub,h,hc]; abel⟩
  have total := sum_rows (univ : Finset (G p))
  simp_rw [equal] at total
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at total
  exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos total

end Two020
