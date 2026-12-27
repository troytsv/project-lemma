import TinyEightSpare

namespace Interval.Eight.Regular
open Cube
set_option maxHeartbeats 900000
set_option maxRecDepth 120000

variable {a g j x y z w : Nat} {P : Board}

structure Hole (a g j:Nat) (P:Board) : Prop extends Small a g j P where
  near:a-4≤j
  zero:P a
  one:P (a+1)
  two:¬P (a+2)
  three:P (a+3)
  four:¬P (a+4)
  five:P (a+5)

local instance (g j y w:Nat) (f:Bool):Decidable (correct g j y w f):=by
  unfold correct;dsimp only;infer_instance

theorem signals43 : ∀ h:Fin 2,∀ t:Fin 2,valid (3+h.val) (9+t.val) →
    correct (3+h.val) (9+t.val) 1 1 true ∧
    correct (3+h.val) (9+t.val) 4 11 true ∧
    correct (3+h.val) (9+t.val) 5 11 true ∧
    correct (3+h.val) (9+t.val) 11 43 true := by decide +kernel

theorem Hole.eval (lo:31≤a) (b:Hole a g j P) (p:y=1 ∨ y=4 ∨ y=5 ∨ y=a-2) :
    Play a 8 (mark a g) true (cut a 8 P y) := by
  have near:=narrowJ lo b.toBase b.near
  have hg:=b.mode
  have l:=b.start
  have d:=signals43 ⟨g-3,by omega⟩ ⟨tag a j-9,by omega⟩
  simp only [show 3+(g-3)=g by omega,show 9+(tag a j-9)=tag a j by omega] at d
  have ⟨s,t,q,r⟩:=d (b.toBase.ok lo)
  have k : y<a ∧ y≠8:=by omega
  have u : ∃ w,correct g (tag a j) (tag a y) w true ∧
      ∀ i,i<6→(cut a 8 P y (a+i) ↔ w.testBit i) := by
    have sy:=(bounds lo y)
    rcases p with h|h|h|h
    · refine ⟨1,by rw [show tag a y=1 by omega];exact s,?_⟩
      intro i f
      by_cases e:i=0
      · subst i;simp [cut,b.zero,D];omega
      have m:Nat.testBit 1 i=false := by exact Nat.testBit_lt_two_pow (by have:=Nat.pow_le_pow_right (by decide:0<2) (by omega:1≤i);omega)
      simp only [cut,D,m,Bool.false_eq_true,iff_false];omega
    all_goals
      first
      | refine ⟨11,by rw [show tag a y=4 by omega];exact t,?_⟩
      | refine ⟨11,by rw [show tag a y=5 by omega];exact q,?_⟩
      | refine ⟨43,by rw [show tag a y=11 by omega];exact r,?_⟩
    all_goals
      intro i f
      have eq : cut a 8 P y (a+i) ↔ i<y ∧ P (a+i) := by
        unfold cut D
        by_cases k:P (a+i) <;> simp [k] <;> omega
      rw [eq]
      have m:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5:=by omega
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [b.zero,b.one,b.two,b.three,b.four,b.five,Nat.testBit] <;> omega
  obtain ⟨w,good,up⟩:=u
  refine .exit ((signals lo hg good ?_ ?_ up).mpr rfl)
  · exact ⟨(b.row _ (by omega)).mpr (by omega),by unfold D;omega⟩
  intro i t
  have e:cell a i<a:=by unfold cell;split <;> omega
  rw [cut,b.row _ e]
  have v:¬D a 8 y (cell a i) ↔ cell a i≠y:=by unfold D;omega
  rw [v]
  exact and_congr (not_congr (tag_slot lo _ _ t)) (not_congr (tag_slot lo _ _ t))

theorem Hole.free (lo:31≤a) (b:Hole a g j P) : ¬mark a g P := by
  have h:=b.start
  have d:=((b.toBase.extra lo).2 (narrowJ lo b.toBase b.near)).2.2.2.1
  refine fun p=>Bool.false_ne_true ((signals lo b.mode d
    ((b.row _ (by omega)).mpr (by omega)) ?_ ?_).mp p)
  · intro i t
    rw [b.row _ (by unfold cell;split <;> omega),and_iff_left (by omega)]
    exact not_congr (tag_slot lo _ _ t)
  intro i f
  have m:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5:=by omega
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [b.zero,b.one,b.two,b.three,b.four,b.five] <;> decide

end Interval.Eight.Regular
