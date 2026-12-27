import ArchLensTray
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000
variable {v : Bool}

theorem Tray.cell (s : Size a c k n) (h : Tray a c k n j P)
    (l : 1≤i) (r : i≤n) (v : Bool) :
    joint a k (board a c P v) i =
      if i<j then stem true else if i=j then cutD else
      if v && decide (i=n) then lastN else crown (ink P (3*a+k+i)) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=h.lo;have :=h.hi
  have z:=pivotRange (a:=a) v
  have q:ink (board a c P v) (3*a+i)=decide (i<j) := by
    apply Bool.eq_iff_iff.mpr
    rw [onB,board,cut,h.first _ (by omega) (by omega),decide_eq_true_eq];unfold D;omega
  have d:ink (board a c P v) (2*a+i)=decide (i≠j) := by
    apply Bool.eq_iff_iff.mpr
    rw [onB,board,cut,h.row _ (by omega) (by omega),decide_eq_true_eq];unfold D;omega
  have u : ink (board a c P v) (2*a+k+i)=(!(v && decide (i=n))) := by
    apply Bool.eq_iff_iff.mpr
    rw [onB,board,cut,h.row _ (by omega) (by omega)]
    cases v <;>simp [pivot,D] <;>omega
  by_cases b : i≤j
  · have w:ink (board a c P v) (3*a+k+i)=false := by
      refine offB.mpr fun p=>?_
      have :=(h.first _ (by omega) (by omega)).mp p.1;omega
    by_cases a₁ : i=j
    · subst i;simp [joint,q,d,w,u,cutD,Nat.ne_of_lt h.hi]
    simp [joint,q,d,w,u,stem,a₁,show i<j by omega,show i≠n by omega]
  rw [joint,q,d,u,ite_eq_right (by omega : ¬i<j),ite_eq_right (by omega : ¬i=j)]
  by_cases z₁ : v && decide (i=n)
  · have w:ink (board a c P v) (3*a+k+i)=false := by
      simp at z₁
      rw [z₁.1];exact offB.mpr fun p=>p.2 (by simp [pivot,D];omega)
    simp [z₁,w,lastN,show ¬i<j by omega,show i≠j by omega]
  have w:ink (board a c P v) (3*a+k+i)=ink P (3*a+k+i) := by
    apply Bool.eq_iff_iff.mpr
    rw [onB,onB,board,cut]
    refine ⟨And.left,fun p=>⟨p,?_⟩⟩
    cases v <;>simp [pivot,D] at z₁ ⊢ <;>omega
  simp [z₁,w,crown,show ¬i<j by omega,show i≠j by omega]

theorem Tray.advance (s : Size a c k n) (_o : n%2=1) (h : Tray a c k n j P)
    (l : 1≤i) (r : i≤n) :
    (joint a k (board a c P v) i,tag a k j P v i) ∈
      ways (odd i) (decide (i=n)) (tag a k j P v (i+1)) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=s.odd;have :=h.hi
  rw [h.cell s l r]
  by_cases b : i<j
  · cases v <;>simp [tag,b,show i≤j by omega,show i+1≤j by omega,ways]
  by_cases e : i=j
  · subst i
    cases v <;>simp [tag,odd,h.even,ways,Nat.ne_of_lt h.hi,show ¬j+1≤j by omega]
  have y : j<i:=by omega
  cases v
  · have u : info a k P i =
        if ink P (3*a+k+i) then (info a k P (i+1)).push (odd i) else info a k P (i+1) := by
      unfold info
      rw [←Nat.add_assoc (3*a+k) i 1]
      split
      · next a₀ =>
        rw [bright (by omega : 3*a+k+i<4*a) (onB.mp a₀)]
        have d:odd (3*a+k+i)=odd i := by apply Bool.eq_iff_iff.mpr;simp [odd];omega
        rw [d]
      next a₀ =>exact quiet (by omega) (mt onB.mpr a₀)
    simp only [tag,ite_eq_right (show ¬i≤j by omega),ite_eq_right (show ¬i+1≤j by omega),
      ite_eq_right b,ite_eq_right e,u]
    cases t:ink P (3*a+k+i) <;>cases d:odd i <;>simp [ways]
  by_cases m : i=n
  · subst i;simp [tag,ways,b,e,show ¬n≤j by omega,show ¬n+1≤j by omega]
  simp only [tag,ite_eq_right (show ¬i≤j by omega),ite_eq_right (show ¬i+1≤j by omega),
    ite_eq_right b,ite_eq_right e]
  cases t:ink P (3*a+k+i) <;>cases d:odd i <;>simp [ways,m]
#print axioms Tray.cell
#print axioms Tray.advance
end Lens
end
end Current.Wide.Arch

