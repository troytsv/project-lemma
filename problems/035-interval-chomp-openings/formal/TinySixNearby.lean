import RotorStartEarly
namespace Interval.Rotor
open Verify

variable {F : Form} {family : Nat → Matrix}
/-- All moves at least three rows short give ordinary opening words.
Only the five closest rows need residual-language subtraction. -/
inductive Nearby (F : Form) (family : Nat → Matrix) (k : Nat) : Nat → Nat → Prop where
  | start : Nearby F family k (k-3) 2
  | add {q d p : Nat} (prev : Nearby F family k q d)
      (row : Done F k (q+1) (family k) (family (min k (q+1))) d p) :
      Nearby F family k (q+1) p

variable {a k q p : Nat} {H : Nat → Nat}

theorem nearby (ha : Fits F a) (hl:4≤F.last) (ok:Start.Labels F family) (g : Good F a k H)
    (base : eval (dfa F (family k) a) k H a 2 = 1) (S : Nearby F family k q p) (bound : q ≤ k+2) :
    eval (dfa F (family k) a) k H a p = 1 ↔
      ¬∃ r i, 1 ≤ r ∧ r ≤ q ∧ i<a ∧ (r=1 → i+F.c≤a) ∧ r<H i ∧
        predicts F family a (min k r) (clipped F a r i H) := by
  induction S with
  | start =>
    refine ⟨fun _ ⟨r,i,l,u,h,e,_,p⟩ => ?_,fun _ => base⟩
    have :=g.2.1
    apply Start.early ha hl ok r l (by omega) i h e
    rw [show min k r=r by omega] at p
    unfold predicts at p ⊢
    rw [eval_congr (G:=fun j=>r+cap F a i j) _ _ _ _ (by
      intro j b;have :=(g.2.2.1 j b).1;unfold clipped cap;repeat' first | omega | split)] at p
    exact p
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

theorem certifiedNearby (ha : Fits F a) (hl:4≤F.last) (cert:Start.Labels F family)
    (assembly : ∀ k, 1≤k → k≤F.last → Nearby F family k (k+2) 1)
    (domain : ∀ k H, Good F a k H → eval (dfa F (family k) a) k H a 2 = 1) :
    WordRule F a (predicts F family a) := by
  intro k H ok
  exact nearby ha hl cert ok (domain k H ok) (assembly k ok.1 ok.2.1) (Nat.le_refl _)

#print axioms nearby
#print axioms certifiedNearby
end Interval.Rotor
