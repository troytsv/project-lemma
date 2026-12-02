import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Design16.Halving

open Finset

abbrev Point := Fin 16
abbrev Block := Finset Point
abbrev Family := Finset Block

def countAcross (family : Family) (triple : Block) : Nat :=
  (family.filter (fun block => triple ⊆ block)).card

def countWithin (witness : Family) (block : Block) : Nat :=
  (witness.filter (fun triple => triple ⊆ block)).card

def Index (r : Nat) (family : Family) : Prop :=
  (∀ block ∈ family, block.card = 7) ∧
  ∀ triple : Block, triple.card = 3 → countAcross family triple = r

theorem incidence_sum (candidate witness : Family) :
    (∑ triple ∈ witness, countAcross candidate triple) =
      ∑ block ∈ candidate, countWithin witness block := by
  calc
    _ = ∑ triple ∈ witness, ∑ block ∈ candidate, (if triple ⊆ block then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro triple _
      simp [countAcross]
    _ = ∑ block ∈ candidate, ∑ triple ∈ witness, (if triple ⊆ block then 1 else 0 : ℕ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro block _
      simp [countWithin]

theorem parity_obstruction (host witness : Family)
    (htriple : ∀ t ∈ witness, t.card = 3) (hodd : witness.card % 2 = 1)
    (heven : ∀ b ∈ host, countWithin witness b % 2 = 0) :
    ∀ candidate : Family, candidate ⊆ host →
      ¬ (∀ t : Block, t.card = 3 → countAcross candidate t = 5) := by
  intro candidate hsub hhalf
  have eq := congrArg (fun n : ℕ => (n : ZMod 2)) (incidence_sum candidate witness)
  simp only [Nat.cast_sum] at eq
  have right : (∑ b ∈ candidate, (countWithin witness b : ZMod 2)) = 0 := by
    apply sum_eq_zero
    intro b hb
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero (heven b (hsub hb))
  have left : (∑ t ∈ witness, (countAcross candidate t : ZMod 2)) = (witness.card : ZMod 2) := by
    calc
      _ = ∑ _t ∈ witness, (1 : ZMod 2) := by
        apply sum_congr rfl
        intro t ht
        rw [hhalf t (htriple t ht)]
        decide
      _ = _ := by simp
  have h := left.symm.trans (eq.trans right)
  rw [ZMod.natCast_eq_zero_iff] at h
  have mod_zero := Nat.mod_eq_zero_of_dvd h
  omega

def ofMask (n : Nat) : Block := Finset.univ.filter (fun i => n.testBit i.val)

def turn (p : Point) : Point :=
  (#[0,8,9,1,11,3,2,10,15,7,6,14,4,12,13,5] : Array Point)[p.val]!

def pointImage (jt : Fin 5 × Point) (p : Point) : Point :=
  Fin.ofNat 16 (((turn^[jt.1.val]) p).val ^^^ jt.2.val)

def orbit (seed : Block) : Family :=
  (Finset.univ : Finset (Fin 5 × Point)).image (fun jt => seed.image (pointImage jt))

def hostOf (m n : Nat) : Family := orbit (ofMask m) ∪ orbit (ofMask n)

end Design16.Halving

#print axioms Design16.Halving.parity_obstruction
