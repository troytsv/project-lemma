import CFanSouth
import CFanEast
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

open EvenCut

structure Five (a c : Nat) : Prop where
  columns : Loss a c (earlier a c) (cut a c (freeGame a c) (c-4))
  fanX : ∀ x, x+4<c → ¬Loss a c (earlier a c) (cut a c (freeGame a c) x)
  fanL : ∀ x, c-4<x → x<a+4-2*c → x≠c-2 → afterTwo a c x 0
  fanW : ∀ j, 2≤j → j+6≤c → j%2=0 → afterTwo a c (a+j-1) j
  fanE : ∀ x, 2*a-3≤x → x+8≤2*a+c → afterTwo a c x (c-7)

theorem doublePlay (u : Nat) :
    long a p u u=cut a (p+4) (freeGame a (p+4)) u := by
  funext z; apply propext
  exact ⟨And.left,fun h=>⟨h,h.2⟩⟩

theorem fiveAux (lo : 4≤p) (even : p%2=0) (w : 4*p+14≤a)
    (ea : a%2=0) : Five a (p+4) := by
  have shortv : ∀ v, v≤p → foldL a p v=v := by
    intro v b; unfold foldL top; rw [ite_eq_right (by omega)]
  constructor
  · rw [show p+4-4=p by omega,←doublePlay]
    have h := Oshape lo w
    have t : Pattern a p (short a p p (foldL a p p)) (fun _=>.full) true :=
      (shortv p (by omega)).symm ▸ h
    exact (Pattern.result lo even w ea (by omega) t).mpr rfl
  · intro x b
    rw [←doublePlay]
    have t : Pattern a p (short a p x (foldL a p x)) (routeX x) false := by
      rw [shortv _ (by omega)];exact Xshape lo w (by omega)
    rw [Pattern.result lo even w ea (by omega) t]
    decide
  · intro x l h n
    have t : Pattern a p (short a p 0 (foldL a p x)) (routeR p (foldL a p x)) true := by
      apply Rshape lo w <;> unfold foldL top upper <;> split <;> omega
    exact (Pattern.result lo even w ea (by omega) t).mpr rfl
  · intro j l h e
    have t : Pattern a p (short a p j (foldL a p (a+j-1))) (routeW j) true := by
      rw [foldL,ite_eq_right (by unfold upper; omega)]
      exact Wshape lo w l (by omega) e
    exact (Pattern.result lo even w ea (by omega) t).mpr rfl
  intro x l h
  have t : Pattern a p (short a p (p+4-7) (foldL a p x)) (routeE a (p+4-7) x) true := by
    rw [foldL,ite_eq_right (by unfold upper; omega)]
    exact Eshape lo w even l (by omega) (by omega)
  exact (Pattern.result lo even w ea (by omega) t).mpr rfl

theorem five (s : Size a c) : Five a c := by
  have := s.offset; have := s.wide; have := s.cEven
  obtain ⟨p,e⟩ := Nat.exists_eq_add_of_le (show 4≤c by omega)
  rw [Nat.add_comm] at e; rw [e]
  exact fiveAux (by omega) (by omega) (by omega) s.aEven
#print axioms five

end
end Current.Fan
