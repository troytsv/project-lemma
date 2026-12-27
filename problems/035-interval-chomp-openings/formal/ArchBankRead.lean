import ArchBankData
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Bank
open Profile CapeRead Relay Cape
set_option maxHeartbeats 1800000
structure Pier (a c k n : Nat) (P : Pos) : Prop extends Ready a c P where
  limit : ∀ y, P y → y+1<4*a
  full : ∀ y, 2*a≤y → y+1<3*a → P y
  hole : ¬P (3*a-1)
  q0 : P (3*a)
  q1 : P (3*a+1)
  beacon : 0<pop P (3*a+(n-2)) (3*a+k+1)

def lowAt (a : Nat) (P : Pos) (i : Nat) := ink P (3*a+i)
def upperAt (a k : Nat) (P : Pos) (i : Nat) := ink P (3*a+k+i)
def signal (a k : Nat) (P : Pos) (i t : Nat) : Signal :=
  let u:=pop P (3*a+i) (3*a+k+1)
  ⟨t,odd (u+pop P (3*a+k+i) (4*a)),decide (0<u)⟩

theorem head0 (s : Size a c k n) (P : Pos) : signal a k P (k+1) 3∈l0 := by
  have :=s.sum;have :=s.offset;have :=s.wide
  unfold signal
  rw [pop0 (P:=P) (l:=3*a+(k+1)) (r:=3*a+k+1) (by intros;omega),
    pop0 (P:=P) (l:=3*a+k+(k+1)) (r:=4*a) (by intros;omega)]
  decide

theorem parity (x y : Bool) (j d : Nat) :
    odd ((x.toNat+j)+(y.toNat+d)) = ((odd (j+d) ^^ x) ^^ y) := by
  rw [show x.toNat+j+(y.toNat+d)=y.toNat+(x.toNat+(j+d)) by omega,bitParity,bitParity]

theorem now (s : Size a c k n) (p : Pier a c k n P) (v : i≤k) (f : Run) :
    signal a k P i (f t (lowAt a P i) (upperAt a k P i)) =
    fire f (signal a k P (i+1) t) (lowAt a P i) (upperAt a k P i) := by
  have :=s.sum;have :=s.offset
  have x : pop P (3*a+k+i) (4*a)=(ink P (3*a+k+i)).toNat+pop P (3*a+k+(i+1)) (4*a) := by
    rw [inkNat,← Nat.add_assoc (3*a+k) i 1]
    by_cases l:3*a+k+i<4*a
    · exact popFront P l
    rw [pop0 (by intros;omega),bit0 (by intro w;have :=p.limit _ w;omega),
        pop0 (by intros;omega)]
  unfold signal lowAt upperAt fire
  simp only
  rw [popFront P (by omega : 3*a+i<3*a+k+1), x, ← inkNat, parity,bitSeen,Nat.add_assoc (3*a) i 1]

theorem scan {f : Run} {l r : List Signal} {e d : Bool}
    (z : Test f l r e d) (s : Size a c k n) (p : Pier a c k n P) (v : i≤k)
    (w : signal a k P (i+1) t∈l) (hi : e=true → n≤i) (g : d=true → i=n-2) :
    signal a k P i (f t (lowAt a P i) (upperAt a k P i))∈r := by
  have :=s.sum;have :=s.offset;have :=s.big
  rw [now s p v]
  refine z _ w _ _ (fun h=>?_) (fun h=>?_)
  · have :=hi h
    exact offB.mpr fun b=>by have :=p.limit _ b;omega
  have l:=p.beacon
  rw [←g h,popFront P (by omega : 3*a+i<3*a+k+1),←inkNat,Nat.add_assoc (3*a) i 1] at l
  have q:=decide_eq_true l
  rw [bitSeen] at q
  exact q

theorem edge (s : Size a c k n) (p : Pier a c k n P) (l : 1≤i) (u : i≤k) :
    slot a P i=⟨lowAt a P i,true⟩ := by
  have :=s.sum;have :=s.offset;have :=s.big
  unfold slot lowAt;rw [onB.mpr (p.full (2*a+i) (by omega) (by omega))]

theorem jointFull (s : Size a c k n) (p : Pier a c k n P) (u : i<n) :
    joint a k P i=⟨lowAt a P i,true,upperAt a k P i,true⟩ := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  unfold joint lowAt upperAt
  rw [onB.mpr (p.full (2*a+i) (by omega) (by omega)),onB.mpr (p.full (2*a+k+i) (by omega) (by omega))]

theorem last (s : Size a c k n) (p : Pier a c k n P) :
    joint a k P n=⟨lowAt a P n,true,false,false⟩ ∧ upperAt a k P n=false := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  have b:=offB.mpr (show ¬P (3*a+k+n) by intro q;have :=p.limit _ q;omega)
  have z:=offB.mpr (show ¬P (2*a+k+n) by rw [show 2*a+k+n=3*a-1 by omega];exact p.hole)
  refine ⟨?_,b⟩
  unfold joint lowAt
  rw [onB.mpr (p.full (2*a+n) (by omega) (by omega)),b,z]
#print axioms scan
end Bank
end
end Current.Wide.Arch

