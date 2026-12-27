import EightHeadChainLaws
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

theorem different (hg:g=3∨g=4) (ue:u%2<e) (ve:t%2<e)
    (kp:k%2≠n%2) (p:(pair g e f k u).testBit m) : ¬(pair g e f n t).testBit m := by
  intro w
  have dis (r) (h:r%2<e) : ¬((slim (terminal g e f)).testBit m ∧ (table g e f 1 (r%2)).testBit m):=by
    have d:=calcEq (f:=f) hg (by omega) h
    rw [d.plain,←Bool.and_eq_true_iff,←Nat.testBit_and,d.disjoint,Nat.zero_testBit];decide
  unfold pair at p w
  split at p <;>split at w
  · omega
  · exact dis _ ve ⟨p,w⟩
  · exact dis _ ue ⟨w,p⟩
  omega

theorem side (hg:g=3∨g=4) (ue:u%2<e) (p:(pair g e f k u).testBit m) :
    ¬(slim (terminal g e (f+1))).testBit m ∧ ¬(table g e (f+1) 1 (u%2)).testBit m ∧
    (u%2+1<e → ¬(table g (e-1) f 1 (u%2)).testBit m):=by
  have d:=calcEq (f:=f) hg (by omega) ue
  have b:(table g e f 0 0 ||| table g e f 1 (u%2)).testBit m:=by
    rw [Nat.testBit_or,Bool.or_eq_true]
    unfold pair at p
    split at p
    · exact .inl (d.plain ▸ p)
    exact .inr p
  have z:=congrArg (fun x:Nat=>x.testBit m) d.side
  simp only [Nat.testBit_and,b,Bool.true_and,Nat.zero_testBit,Nat.testBit_or,Bool.or_eq_false_iff] at z
  refine ⟨Bool.eq_false_iff.mp z.1.1,Bool.eq_false_iff.mp z.1.2,fun l=>?_⟩
  have c:=z.2;rw [ite_eq_left l] at c;exact Bool.eq_false_iff.mp c

theorem predEast (hg:g=3∨g=4) (ue:u%2<e) (f1:0<f)
    (p:(pair g e f k u).testBit m) (n:Nat) : ¬(pair g e (f-1) n u).testBit m := by
  have d:=side hg ue p
  unfold pair;split
  · rw [old_eq (.inl rfl) (by omega:(f-1)%2=(f+1)%2)];exact d.1
  rw [table_eq (.inl rfl) (by omega:(f-1)%2=(f+1)%2) rfl rfl]
  exact d.2.1

theorem predWest (hg:g=3∨g=4) (ue:u%2<e) (s:m<8192)
    (p:(pair g e f k u).testBit m) (n:Nat) (a:n≠0 → u%2+1<e):
    ¬(pair g (e-1) f n u).testBit m:=by
  unfold pair;split
  · exact ((readEq hg ue s _ _).mp p).2.1
  exact (side hg ue p).2.2 (a (by omega))

theorem turnEast (hg:g=3∨g=4) (ue:u%2<e) (f1:0<f) (k:4≤e ∨ (e=3 ∧ u%2=0) ∨ e≤u%2+1)
    (d:(e+f)%2=u%2):
    turn g e f (u%2)=table g e (f-1) 1 (u%2):=by
  rw [table_eq (.inl rfl) (by omega:(f-1)%2=(f+1)%2) rfl rfl,turn]
  split
  · by_cases h:e=3
    · subst e
      rw [show u%2=0 by omega,table_eq (e:=3-1) (.inl rfl) (by omega:f%2=1%2) rfl rfl,
        table_eq (e:=3) (.inl rfl) (by omega:(f+1)%2=0%2) rfl rfl]
      rcases hg with rfl|rfl <;>decide +kernel
    exact (calcEq hg (by omega) ue).same (by assumption) (by omega)
  rfl
end
end Interval.Eight.Chain
