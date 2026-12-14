module

public import Deletion019.PhysicalD

@[expose] public section

namespace PilotD
open Finset Modular019
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem d28 :
    let A : Finset (ZMod 43) := {0,3,12,5,11,25}
    A = {0,0+3,0+4*3,5,5+2*3,25} ∧
    A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = 28 ∧
    ∀ z ∈ A, (reflections (A.erase z)).card = 22 := by
  unfold ProgressionFree
  decide +kernel

theorem d27 :
    let A : Finset (ZMod 37) := {14,17,26,19,25,0}
    A = {14,14+3,14+4*3,19,19+2*3,0} ∧
    A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = 27 ∧
    (∀ z ∈ A, 21 ≤ (reflections (A.erase z)).card) ∧
    ([14,17,26,19,25,0].map (fun z => (reflections (A.erase z)).card)) =
        [21,21,22,23,21,22] := by
  unfold ProgressionFree
  decide +kernel

def Bound (m n : ℕ) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], ∀ A : Finset (ZMod p), ∀ a d u w : ZMod p,
    A = {a,a+d,a+4*d,u,u+2*d,w} → A.card = 6 →
    (∀ r ∈ A, ∀ s ∈ A, ∀ t ∈ A, r+t=2*s → r=s) →
    ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ m →
    ∃ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image (fun q => 2*q.1-q.2)).card ≤ n

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

theorem sharp_input (m : ℕ) : Bound m 21 ↔ m ≤ 27 := by
  constructor
  · intro h
    by_contra! hm
    obtain ⟨he,hc,hf,hs,hd⟩ := d28
    obtain ⟨z,hz,hsmall⟩ := h 43 _ 0 3 5 25 he hc hf (hs.le.trans hm)
    exact (by decide : ¬22 ≤ 21) ((hd z hz).ge.trans hsmall)
  · intro hm p inst A a d u w he hc hf hs
    exact prime_chartD p A a d u w he hc hf (hs.trans hm)

theorem sharp_output (n : ℕ) : Bound 27 n ↔ 21 ≤ n := by
  constructor
  · intro h
    obtain ⟨he,hc,hf,hs,hd,_⟩ := d27
    obtain ⟨z,hz,hsmall⟩ := h 37 _ 14 3 19 0 he hc hf hs.le
    exact (hd z hz).trans hsmall
  · intro hn p inst A a d u w he hc hf hs
    obtain ⟨z,hz,hsmall⟩ := prime_chartD p A a d u w he hc hf hs
    exact ⟨z,hz,hsmall.trans hn⟩

#print axioms d28
#print axioms d27
#print axioms sharp_input
#print axioms sharp_output
end PilotD
