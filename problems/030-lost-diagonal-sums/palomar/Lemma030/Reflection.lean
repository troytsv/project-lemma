module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Reflections of a finite set. All pairs, including diagonal pairs, contribute.
The ambient additive group need not be finite.
-/

namespace Reflection
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def Free (B : Finset G) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = b + b → a = b

def values (B : Finset G) : Finset G :=
  (B ×ˢ B).image fun q => q.1 + q.1 - q.2

def sums (A B : Finset G) : Finset G :=
  (A ×ˢ B).image fun q => q.1 + q.2

def restricted (A B : Finset G) : Finset G :=
  ((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2

def off (B : Finset G) := values B \ B

def D (B : Finset G) :=
  ((B ×ˢ B).image fun q => q.2 - q.1).erase 0

def r (B : Finset G) (d : G) := #{a ∈ B | a + d ∈ B}

def f (B : Finset G) (t : G) := #{a ∈ B | a + a - t ∈ B}

def mass (B : Finset G) := B.card * (B.card - 1)

def E (B : Finset G) := ∑ d ∈ D B, r B d * r B (d + d)

def X (B : Finset G) := ∑ d ∈ D B, r B d ^ 2

omit [AddCommGroup G] [DecidableEq G] in
lemma mass_add (B : Finset G) : mass B + B.card = B.card * B.card := by
  unfold mass
  by_cases h : B.card = 0
  · simp [h]
  rw [← Nat.mul_succ]
  congr 1
  omega

lemma diag_sub (B : Finset G) : B ⊆ values B := by
  intro a ha
  exact mem_image.mpr ⟨(a,a), mem_product.mpr ⟨ha,ha⟩, add_sub_cancel_right a a⟩

lemma split_card (B : Finset G) : (off B).card + B.card = (values B).card :=
  card_sdiff_add_card_eq_card (diag_sub B)

lemma mem_D {B : Finset G} {d : G} :
    d ∈ D B ↔ d ≠ 0 ∧ 0 < r B d := by
  simp only [D, mem_erase, mem_image, mem_product, Prod.exists, r, card_pos,
    Finset.Nonempty, mem_filter]
  constructor
  · rintro ⟨h,a,b,⟨ha,hb⟩,rfl⟩
    exact ⟨h,a,ha,by simpa using hb⟩
  · rintro ⟨h,a,ha,hb⟩
    exact ⟨h,a,a+d,⟨ha,hb⟩,by abel⟩

lemma r_neg (B : Finset G) (d : G) : r B (-d) = r B d := by
  unfold r
  apply card_bij' (fun x _ => x + -d) (fun x _ => x+d)
  · intro x hx
    simp only [mem_filter] at *
    exact ⟨hx.2, by simpa using hx.1⟩
  · intro x hx
    simp only [mem_filter] at *
    exact ⟨hx.2, by simpa using hx.1⟩
  · intros
    simp
  · intros
    simp

lemma f_diag {B : Finset G} (h : Free B) {b : G} (hb : b ∈ B) :
    f B b = 1 := by
  unfold f
  suffices {a ∈ B | a+a-b ∈ B} = {b} by rw [this, card_singleton]
  ext a
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨ha,hc⟩
    exact (h _ hb _ ha _ hc (by abel)).symm
  · rintro rfl
    simpa using hb

end Reflection
