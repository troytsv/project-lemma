module

public import Chomp026.Sound
public import Chomp026.Tables
public import Chomp026.Opening

@[expose] public section

namespace Six
open Verify

def family (k : Nat) : Matrix :=
  match k with
  | 1 => B01 | 2 => B02 | 3 => B03 | 4 => B04 | 5 => B05
  | 6 => B06 | 7 => B07 | 8 => B08 | 9 => B09 | _ => B10

def predicts (a k : Nat) (H : Nat → Nat) : Prop :=
  eval (dfa (family k) a) k H a 1 = 1

/-- Start with the valid words. After step q the surviving parents have no
    accepted child reachable by a move in rows 1 through q. -/
inductive Sweep (k : Nat) : Nat → Nat → Prop where
  | start : Sweep k 0 2
  | add {q d p : Nat} (prev : Sweep k q d)
      (row : Done k (q+1) (family k) (family (min k (q+1))) d p) :
      Sweep k (q+1) p

variable {a k q p : Nat} {H : Nat → Nat}

theorem sweep (ha : 39 ≤ a) (ho : a%2=1) (g : Good a k H)
    (base : eval (dfa (family k) a) k H a 2 = 1) (S : Sweep k q p) (bound : q ≤ k+2) :
    eval (dfa (family k) a) k H a p = 1 ↔
      ¬∃ r i, 1 ≤ r ∧ r ≤ q ∧ i<a ∧ (r=1 → i+6≤a) ∧ r<H i ∧
        predicts a (min k r) (clipped a r i H) := by
  induction S with
  | start =>
    refine ⟨fun _ ⟨_,_,_,_,_⟩ => by omega,fun _ => base⟩
  | @add q d p prev row ih =>
    obtain ⟨R,J,cert⟩ := row
    have root : Main a R 0 d p (fun _ => 1) := by
      unfold Main
      rw [stage_zero ha ho]
      exact ⟨0,cert.root⟩
    have n := narrow (pass_laws cert ha ho) ha g (by omega) bound root
    rw [n,ih (by omega)]
    constructor
    · rintro ⟨old,last⟩ ⟨r,i,h1,h2,rest⟩
      rcases Nat.lt_or_eq_of_le h2 with h | rfl
      · exact old ⟨r,i,h1,by omega,rest⟩
      · exact last ⟨i,rest⟩
    · intro no
      constructor
      · rintro ⟨r,i,h1,h2,rest⟩
        exact no ⟨r,i,h1,by omega,rest⟩
      · rintro ⟨i,rest⟩
        exact no ⟨q+1,i,by omega,by omega,rest⟩

theorem certifiedByRows (ha : 39 ≤ a) (ho : a%2=1)
    (assembly : ∀ k, 1≤k → k≤10 → Sweep k (k+2) 1)
    (domain : ∀ k H, Good a k H → eval (dfa (family k) a) k H a 2 = 1)
    (openingOK : Approves B10) : Certified a := by
  apply words_certified a ha (predicts a)
  · intro k H G eq
    unfold predicts
    rw [eval_congr _ k a 1 eq]
  · exact opening_accept ha ho openingOK
  · intro k H ok
    exact sweep ha ho ok (domain k H ok) (assembly k ok.1 ok.2.1) (Nat.le_refl _)

theorem openingOK : Approves B10 := by decide +kernel

#print axioms pass_laws
#print axioms sweep
#print axioms certifiedByRows
#print axioms openingOK
end Six
