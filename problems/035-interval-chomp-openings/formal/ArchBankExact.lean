import ArchBankBoundary
import ArchRelayComplete
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Bank
open Profile CapeRead Relay Cape
set_option maxHeartbeats 1800000
theorem five (s : Size a c k n) : pop (checkAt a c k n) (3*a) (4*a)=5 := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  have g (x) (l : 3*a≤x) :
      checkAt a c k n x ↔ x=3*a ∨ x=3*a+1 ∨ x+3=3*a+n ∨ x=3*a+k+1 ∨ x+3=4*a := by
    unfold checkAt;rw [and_iff_right (real s (by omega))];omega
  have v (l r x : Nat) (lo : 3*a≤l) (i : l≤x) (e : x<r)
      (q : x=3*a ∨ x=3*a+1 ∨ x+3=3*a+n ∨ x=3*a+k+1 ∨ x+3=4*a)
      (d : ∀ z, l≤z → z<r →
        (z=3*a ∨ z=3*a+1 ∨ z+3=3*a+n ∨ z=3*a+k+1 ∨ z+3=4*a) → z=x) :
      pop (checkAt a c k n) l r=1 :=
    popSingle i e ((g x (by omega)).mpr q) fun z u w h=>d z u w ((g _ (by omega)).mp h)
  rw [Rim.popAdd _ (by omega : 3*a≤3*a+1) (by omega : 3*a+1≤4*a),
    Rim.popAdd _ (by omega : 3*a+1≤3*a+2) (by omega : 3*a+2≤4*a),
    Rim.popAdd _ (by omega : 3*a+2≤3*a+n) (by omega : 3*a+n≤4*a),
    Rim.popAdd _ (by omega : 3*a+n≤3*a+k+2) (by omega : 3*a+k+2≤4*a)]
  rw [v _ _ (3*a) (by omega) (by omega) (by omega) (by omega) (by intros;omega),
      v _ _ (3*a+1) (by omega) (by omega) (by omega) (by omega) (by intros;omega),
      v _ _ (3*a+n-3) (by omega) (by omega) (by omega) (by omega) (by intros;omega),
      v _ _ (3*a+k+1) (by omega) (by omega) (by omega) (by omega) (by intros;omega),
      v _ _ (4*a-3) (by omega) (by omega) (by omega) (by omega) (by intros;omega)]

theorem exactCount (s : Size a c k n) (o : n%2=1) (h : Pier a c k n P) :
    Loss a c off P ↔ pop P (3*a) (4*a)%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=s.odd
  obtain ⟨r,l⟩:∃ r,n+(0+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨m,u⟩:∃ m,3+2*m+4=n := ⟨(n-7)/2,by omega⟩
  rw [←lowerBoard s (CapeWord.certify l u) h.toReady (by intro i p;have :=h.limit _ p;omega),
      calculate,count s h l u]

theorem positive (l : g≤x) (u : x<t) (e : P x) : 0<pop P g t := by
  have :=popDrop l u e (Q:=fun z=>P z ∧ z≠x) (by intros;rfl)
  omega

theorem best (s : Size a c k n) (o : n%2=1) (j : Nat) :
    (∀ P, Front a c (Physical.Board a c) (3*a-1) P → ¬P (3*a-1) →
      (∀ y, P y → y+1<4*a) → P (3*a) → P (3*a+1) →
      (∃ i, j≤i ∧ i≤k ∧ P (3*a+i)) →
      (Loss a c off P ↔ pop P (3*a) (4*a)%2=1)) ↔ n-2≤j := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  constructor
  · intro p;apply Nat.le_of_not_gt;intro v
    have g:=p _ (reaches s)
      (by rintro ⟨_,q⟩;omega)
      (fun _ q=>by obtain ⟨_,t⟩:=q;omega)
      ⟨real s (by omega),by omega⟩ ⟨real s (by omega),by omega⟩
      ⟨n-3,by omega,by omega,real s (by omega),by omega⟩
    have w:=reply s (acceptsAll s o)
    exact (recursion.mp (g.mpr (by rw [five s]))).2 ⟨3*a-2,w⟩
  rintro d P f h r l e ⟨i,u,t,y⟩
  have m:=frontRoom s.region (by omega : 2*a≤3*a-1) f
  exact exactCount s o ⟨m.toReady,r,(fun _ b v=>m.haveAt _ b (by omega)),h,l,e,
    positive (by omega) (by omega) y⟩
#print axioms five
#print axioms best
end Bank
end
end Current.Wide.Arch

