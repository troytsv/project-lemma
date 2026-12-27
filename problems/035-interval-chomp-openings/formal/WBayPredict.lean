import WBayRemainder
import WBayApply
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

open Lens

def reads (p : Nat) (P : Pos) (i : Nat) : Nat → Script
  | 0 => []
  | n+1 => ⟨.left,Fan.present P (p+i)⟩ :: reads p P (i+1) n

def script (a p n k : Nat) (P : Pos) := reads p P 0 n ++ whole a p P k

theorem lefts (k i : Nat) (P : Pos) (l : Script) (t : Nat) :
    root t (reads p P i k ++ l) 0 (decide (pop P p (p+i)%2=0)) 3 ↔
    root t l 0 (decide (pop P p (p+(i+k))%2=0)) 3 := by
  induction k generalizing i with
  | zero => simp [reads]
  | succ k ih =>
    have h : (decide (pop P p (p+i)%2=0) != Fan.present P (p+i)) =
        decide (pop P p (p+(i+1))%2=0) := by
      apply Bool.eq_iff_iff.mpr
      rw [←Nat.add_assoc,Fan.popAdd _ (show p≤p+i by omega)]
      rcases digit P (p+i) with ⟨b,q⟩|⟨b,q⟩ <;> simp [Fan.present,b,q] <;> omega
    rw [reads,List.cons_append,root]
    simp only [Action.fresh,Bool.false_eq_true,false_and,false_or,Action.shift,Action.ring,
      Action.par,h,ih,show i+1+k=i+(k+1) by omega]

theorem predict (s : Size a p n g) (m : Whole a p n g P) (b : 4+2*k=p) :
    root Fan.A73 (script a p n k P) 0 true 3 ↔ marked a p P := by
  have := s.left;have := s.wide
  have start := lefts (p:=p) n 0 P (whole a p P k) Fan.A73
  have z : p+(0+n)=Fan.upper a p := by unfold Fan.upper;omega
  rw [z,Nat.add_zero,Fan.popSelf] at start
  change root _ (script a p n k P) 0 true 3 ↔ root _ (whole a p P k) 0 (O a p P) 3 at start
  obtain ⟨f,v,l,t⟩ := wholeFacts s m b
  rw [start,route (i:=0) f,Pushed,v,l,Nat.zero_add]
  unfold marked
  apply or_congr
  · simpa only [Bell.alarm,beq_iff_eq] using Bell.lit a p P
  refine exists_congr fun j=>?_
  rw [and_iff_right (Nat.zero_le _)]
  exact and_congr_right fun r=>by
    rw [t j r,Delta.Narrow.judge (m.after s r) b.symm];rfl
#print axioms predict
end
end Current.Wide.Bay

