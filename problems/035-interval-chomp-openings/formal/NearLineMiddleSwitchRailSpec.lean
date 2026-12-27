import NearLineMiddleSwitchForms
import NearLineMiddleSwitchArchSpec
import NearLineMiddlePassSpurSpec
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing

def Stock (a c : Nat) (P : Board) := ∀ z, a+(c-2)≤z → z<2*a → P z

structure Post (a c y r : Nat) (P : Board) extends Frame a c P where
  top : y<c-2
  oddB : y%2=1
  stock : Stock a c P
  prefixB : ∀ i,i<r → P (a+i)
  first : ¬P (a+r)
  second : ¬P (a+y)
  pre : P (a+(y-1))
  endB : ∀ i,y<i → i<c-2 → P (a+i)
  lowC : ∀ i,i<k a c → (P (2*a+i) ↔ i<r)
  highC : ∀ z,2*a+k a c≤z → z<3*a → P z → 2*a+k a c+(y+1)≤z ∧ z<3*a-5
  evenC : Anchor.far a c P%2=0
  roof : ∀ z,P z → z<3*a+r
  d0 : ¬P (3*a)

structure Rise (a c h y r : Nat) (P : Board) extends Post a c y r P where
  low : 3≤h
  odd : h%2=1
  span : h<y
  pos : 1≤r
  before : r=h ∨ r+4≤h
  parity : r%2=1
  start : pairs P (a+r) (a+(h-2))
  guardB : P (a+(h-2)) ∧ P (a+(h-1))
  gap : ¬P (a+h)
  mid : pairs P (a+(h+1)) (a+(y-1))
  line : pairs P (3*a+1) (3*a+min r (h-2))
  tag : r=h → P (3*a+(h-2)) ∧ ¬P (3*a+(h-1))

structure Flat (a c y r : Nat) (P : Board) extends Post a c y r P where
  low : 2≤r
  le : r+3≤y
  evenR : r%2=0
  aligned : pairs P a (a+(y-1))
  line : Trace P (3*a) (3*a+r) 1

def Family (a c : Nat) (P : Board) :=
  (∃ h y r,Rise a c h y r P) ∨ ∃ y r,Flat a c y r P

theorem Stock.count (s : Size a c) (f : Stock a c P) (_d : i≤c-2) : H a c P i=c-1-i := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold H;rw [popfull (fun z b v=>f _ (by omega) v)];omega

theorem Stock.high (s : Size a c) (f : Stock a c P) (v : a+2*(c-1)≤z) (d : z<2*a) :
    P z := by have :=s.offset;exact f _ (by omega) d

theorem Post.count (s : Size a c) (f : Post a c y r P)
    (_d : r≤c-3) (b : i≤c-2) :
    pop P (2*a) (2*a+i)=min r i := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  rw [Gap.add _ (j:=2*a+min r i) (by omega) (by omega),
    popfull (by intro z l v; obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l; exact (f.lowC _ (by omega)).mpr (by omega)),
    pop0 (l:=2*a+min r i) (by
      intro z l v p
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
      have := (f.lowC _ (by omega)).mp p; omega)]
  omega


theorem Post.far (s : Size a c) (f : Post a c y r P)
    (l : r<y) (b : 2*a≤z) (u : z<3*a) (p : P z) :
    z<2*a+r ∨ 2*a+k a c+r≤z := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  by_cases d : z<2*a+k a c
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b
    have := (f.lowC _ (by omega)).mp p;omega
  have :=f.highC _ (by omega) u p;omega

#print axioms Post.count
end
end NearPass.Switch.Rails
