import EightHeadChainReduce
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

def pair (g e f k u:Nat) :=
    if k%2=0 then slim (terminal g e f) else table g e f 1 (u%2)

structure Equations (g e f u:Nat) : Prop where
  plain : slim (terminal g e f)=table g e f 0 0
  first : table g e f 0 0=law g e f 0 u
  next : table g e f 1 u=law g e f 1 u
  disjoint : table g e f 0 0 &&& table g e f 1 u = 0
  side : (table g e f 0 0 ||| table g e f 1 u) &&&
   (slim (terminal g e (f+1)) ||| table g e (f+1) 1 u |||
     (if u+1<e then table g (e-1) f 1 u else 0))=0
  same : u+1<e → 4≤e → table g (e-1) f 1 u=table g e (f+1) 1 u

theorem calcEq (hg:g=3∨g=4) (hu:u<2) (ue:u<e):Equations g e f u:=by
  have r:=checked (f:=f) hg hu ue
  simp only [test,Bool.and_eq_true_iff,beq_iff_eq] at r
  obtain ⟨⟨⟨⟨⟨p,q⟩,b⟩,d⟩,s⟩,t⟩:=r
  exact ⟨p,q,b,d,s,fun x y=>beq_iff_eq.mp (by rwa [ite_eq_left (And.intro x y)] at t)⟩

theorem table_even (g e f t:Nat) : table g e f 0 t=table g e f 0 0:=by
  unfold table;split
  · simp [z1]
  split; simp [z2];simp [stable,z4]

theorem pair_eq (hg:g=3∨g=4) (he:0<e) (f k u:Nat):
    pair g e f k u=table g e f (k%2) (u%2):=by
  unfold pair
  split
  · rename_i p;rw [p,table_even]
    exact (calcEq hg (by decide:0<2) he).plain
  rw [show k%2=1 by omega]

theorem equation (hg:g=3∨g=4) (ue:u%2<e) (f k:Nat) :
    pair g e f k u=law g e f (k%2) (u%2):=by
  have d:=calcEq (f:=f) hg (by omega) ue
  rw [pair_eq hg (by omega)]
  rcases (show k%2=0∨k%2=1 by omega) with h|h
  · rw [h,table_even];exact d.first
  rw [h];exact d.next

theorem readEq (hg:g=3∨g=4) (ue:u%2<e) (s:m<8192) (f k:Nat):
    (pair g e f k u).testBit m ↔ ¬(danger g e f).testBit m ∧
      ¬(slim (terminal g (e-1) f)).testBit m ∧
      ¬(k%2=1 ∧ (slim (terminal g e f)).testBit m) ∧
      ¬((k%2=1 ∧ (e+f)%2=u%2) ∧ (turn g e f (u%2)).testBit m) ∧
      ¬(quiet (pair g e f k u)).testBit m := by
  conv => lhs;rw [equation hg ue,law,Nat.testBit_xor,sky_ok (n:=13) s,
    Bool.true_xor,Bool.not_eq_true',←Bool.not_eq_true]
  have eq : ∀ (p:Prop) [Decidable p] (b:Nat), (if p then b else 0).testBit m ↔ p ∧ b.testBit m :=
    by intro p _ b;split <;>simp_all
  rw [pair_eq hg (by omega)]
  have r:=(calcEq (f:=f) hg (by omega) ue).plain
  simp only [Nat.testBit_or,Bool.or_eq_true,not_or,price,prior,missing,eq,r,and_assoc]
end
end Interval.Eight.Chain
