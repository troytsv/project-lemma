module

public import Deletion019.Clear

@[expose] public section

open Finset
namespace Score27Path

/-- The target without any hypothesis about coordinates or the characteristic. -/
def Deletion (R : Type*) [CommRing R] [DecidableEq R] : Prop :=
  ∀ A : Finset R, A.card = 6 →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a=b) →
    ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ 27 →
    ∃ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image (fun q => 2*q.1-q.2)).card ≤ 21

/-- This finite-set statement has two unrestricted scalar parameters, x and y. -/
def FourCases (K : Type*) [Field K] [DecidableEq K] : Prop :=
  ∀ x y : K, ∀ B : Finset K,
    (B = {0,1,x,x+1,y,y+2} ∨ B = {0,1,x,x+2,y,y+2} ∨
      B = {0,1,x,x+2,y,y+4} ∨ B = {0,1,4,x,x+2,y}) →
    B.card = 6 →
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a+c = 2*b → a=b) →
    ((B ×ˢ B).image (fun q => 2*q.1-q.2)).card = 27 →
    (∀ z ∈ B, (((B.erase z) ×ˢ (B.erase z)).image (fun q => 2*q.1-q.2)).card = 22) →
    False

theorem refused {R : Type*} [CommRing R] [DecidableEq R] (goal : Deletion R)
    (A : Finset R) (h : ExactScores A) : False := by
  obtain ⟨z,hz,hle⟩ := goal A h.card h.free h.score.le
  change (Modular019.reflections (A.erase z)).card ≤ 21 at hle
  rw [h.erased z hz] at hle
  contradiction

theorem excluded {S K : Type*} [CommRing S] [DecidableEq S] [Field K] [DecidableEq K]
    {φ : S →+* K} {A : Finset S} (casesK : FourCases K) (witness : NormalWitness φ A) :
    False := by
  obtain ⟨_,_,x,y,_,_,_,_,_,_,h,e⟩ := witness
  exact casesK x y _ e h.card h.free h.score h.erased

theorem integer_iff : Deletion ℤ ↔ FourCases ℚ := by
  constructor
  · intro goal x y B _ hc hf hs hd
    obtain ⟨_,_,I,_,h⟩ := exact_integer_lift B ⟨hc,hf,hs,hd⟩
    exact refused goal I h
  · intro tests A hc hf hs
    by_contra! hd
    exact excluded tests (integer_normal A hc hf hs hd)

theorem prime_iff (p : ℕ) [Fact p.Prime] :
    Deletion (ZMod p) ↔ (29 ≤ p → FourCases (ZMod p)) := by
  constructor
  · intro goal _ x y B _ hc hf hs hd
    exact refused goal B ⟨hc,hf,hs,hd⟩
  · intro tests A hc hf hs
    by_contra! hd
    obtain ⟨hp,witness⟩ := prime_normal p A hc hf hs hd
    exact excluded (tests hp) witness

#print axioms integer_iff
#print axioms prime_iff
end Score27Path
