module

public import Proof.Angular

@[expose] public section
namespace Thin.Loss
open Fold Crown
variable {r a : Int} {p q : Dot} {c : Corner}

structure Claim (r : Int) (c : Corner) (p q : Dot) : Prop where
  origin : p=markC r c 0 1 ∨ p=markC r c 1 1
  target : q=auxC r c 0 2 ∨ q=auxC r c 1 2

theorem Claim.source {b : Corner} {z : Dot} (g : Claim r c p q) (h : Claim r b p z)
    (big : 3≤r) : c=b := by
  rcases g.origin with w|w <;> rcases h.origin with e|e <;>
    exact blocksDisjoint big (by omega) (by omega) (w.symm.trans e)

theorem Claim.hot (g : Claim r c p q) (big : 3≤r) : inked r 2 p ∧ ¬Y r p ∧ X r q := by
  rcases g.origin with rfl|rfl <;> rcases g.target with rfl|rfl <;>
    rw [onInk,onY,onX] <;> omega

namespace Board
variable (B : Board r 2 a)

theorem across (z : ¬ B.chosen (markC r c 0 1) (auxC r c 0 2)) :
    live r a c ∧ B.chosen (markC r c 0 1) (auxC r c 0 1) := by
  have := B.hr
  have g (q : Dot) (e : B.chosen (markC r c 0 1) q) :
      q=auxC r c 0 1 ∨ (live r a c ∧ q=auxC r c 0 (2*r+2)) := by
    obtain ⟨l,j,rfl⟩ := pickV r c q
    have a := B.angles e (by decide) (by omega)
    have : ¬ (l=0 ∧ j=2) := fun h => z ((key_eq.mpr h) ▸ e)
    rw [key_eq,key_eq];unfold live;omega
  obtain ⟨x,y,n,t,u⟩ := B.paired (B.dark (p:=markC r c 0 1) (onInk.mpr (by omega)))
  rcases g _ t with hx|⟨f,hx⟩ <;> rcases g _ u with hy|⟨d,hy⟩
  · exact False.elim (n (hx.trans hy.symm))
  · exact ⟨d,hx ▸ t⟩
  · exact ⟨f,hy ▸ u⟩
  exact False.elim (n (hx.trans hy.symm))

theorem moved (z : ¬ B.chosen (markC r c 0 1) (auxC r c 0 2)) :
    B.chosen (markC r c 1 1) (auxC r c 0 2) ∨ B.chosen (markC r c 1 1) (auxC r c 1 2) := by
  have := B.hr
  obtain ⟨f,c0⟩ := B.across z
  have ex := B.contact f
  have g (q : Dot) (e : B.chosen (markC r c 1 1) q) :
      q=auxC r c 0 2 ∨ q=auxC r c 1 2 ∨ q=auxC r c 1 1 := by
    have no : q≠auxC r c 0 1 := by
      intro eq
      have t := B.forced c0 ex (by rw [ne_eq,mark_eq];decide) (eq ▸ e)
      rw [mark_eq,mark_eq] at t
      omega
    obtain ⟨l,j,rfl⟩ := pickV r c q
    have v := B.angles e (by decide) (by omega)
    unfold live at f
    rw [ne_eq,key_eq] at no
    rw [key_eq,key_eq,key_eq]
    omega
  obtain ⟨x,y,n,t,u⟩ := B.paired (B.dark (p:=markC r c 1 1) (onInk.mpr (by omega)))
  rcases g _ t with hx|hx|hx
  · exact .inl (hx ▸ t)
  · exact .inr (hx ▸ t)
  rcases g _ u with hy|hy|hy
  · exact .inl (hy ▸ u)
  · exact .inr (hy ▸ u)
  exact False.elim (n (hx.trans hy.symm))

theorem issue (c : Corner) : ∃ p q, Claim r c p q ∧ B.chosen p q := by
  by_cases w : B.chosen (markC r c 0 1) (auxC r c 0 2)
  · exact ⟨_,_,⟨.inl rfl,.inl rfl⟩,w⟩
  rcases B.moved w with x|x
  · exact ⟨_,_,⟨.inr rfl,.inl rfl⟩,x⟩
  exact ⟨_,_,⟨.inr rfl,.inr rfl⟩,x⟩

end Board
end Thin.Loss
