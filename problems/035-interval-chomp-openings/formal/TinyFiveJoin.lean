import TinyFiveSound
namespace Interval.Rotor
open Verify

variable {F : Form} {family : Nat → Matrix}
def predicts (F : Form) (family : Nat → Matrix) (a k : Nat) (H : Nat → Nat) : Prop :=
  eval (dfa F (family k) a) k H a 1 = 1

/-- Start with the valid words. After step q the surviving parents have no
    accepted child reachable by a move in rows 1 through q. -/
inductive Sweep (F : Form) (family : Nat → Matrix) (k : Nat) : Nat → Nat → Prop where
  | start : Sweep F family k 0 2
  | add {q d p : Nat} (prev : Sweep F family k q d)
      (row : Done F k (q+1) (family k) (family (min k (q+1))) d p) :
      Sweep F family k (q+1) p

variable {a k q p : Nat} {H : Nat → Nat}

theorem sweep (ha : Fits F a) (g : Good F a k H)
    (base : eval (dfa F (family k) a) k H a 2 = 1) (S : Sweep F family k q p) (bound : q ≤ k+2) :
    eval (dfa F (family k) a) k H a p = 1 ↔
      ¬∃ r i, 1 ≤ r ∧ r ≤ q ∧ i<a ∧ (r=1 → i+F.c≤a) ∧ r<H i ∧
        predicts F family a (min k r) (clipped F a r i H) := by
  induction S with
  | start =>
    refine ⟨fun _ ⟨_,_,_,_,_⟩ => by omega,fun _ => base⟩
  | @add q d p prev row ih =>
    obtain ⟨R,J,cert⟩ := row
    have root : Main F a R 0 d p (fun _ => 1) := by
      unfold Main
      rw [stage_zero ha, norm_zero]
      exact ⟨0,cert.root⟩
    have n := narrow (pass_laws cert ha) ha g (by omega) bound root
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

theorem certifiedByRows (ha : Fits F a)
    (assembly : ∀ k, 1≤k → k≤F.last → Sweep F family k (k+2) 1)
    (domain : ∀ k H, Good F a k H → eval (dfa F (family k) a) k H a 2 = 1) :
    WordRule F a (predicts F family a) := by
  intro k H ok
  exact sweep ha ok (domain k H ok) (assembly k ok.1 ok.2.1) (Nat.le_refl _)

#print axioms sweep
#print axioms certifiedByRows
end Interval.Rotor
