import NearLineMiddleSwitchRailBack
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing

theorem Post.tail (s : Size a c) (f : Post a c y r P) :
    above a P=U a P (c-2)+(2*a-(a+(c-2))) ∧
    U a P (c-2)=U a P y+(c-2-(y+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.top
  unfold above U
  constructor
  · rw [Gap.add _ (j:=a+(c-2)) (by omega) (by omega),popfull f.stock]
  rw [Gap.add _ (j:=a+y) (by omega) (by omega),
      Gap.add _ (l:=a+y) (j:=a+(y+1)) (by omega) (by omega),
      pop0 (l:=a+y) (by intro z j v;rw [show z=a+y by omega];exact f.second),
      popfull (l:=a+(y+1)) (by
        intro z l v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
        exact f.endB _ (by omega) (by omega))]
  omega

theorem Rise.counts (s : Size a c) (f : Rise a c h y r P) :
    U a P (c-2)%2=0 ∧ above a P%2=1 ∧ U a P y%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  have j := (f.shift s).even (by omega)
  have g := f.mid.even (by omega)
  have b0 : P a := f.prefixB 0 (by omega)
  have n : U a P y%2=0 := by
    unfold U
    rw [firstBit b0 (by omega),
      Gap.add _ (j:=a+(h-2)) (by omega) (by omega),
      Gap.add _ (l:=a+(h-2)) (j:=a+h) (by omega) (by omega),
      popfull (l:=a+(h-2)) (by
        intro z j v
        rcases show z=a+(h-2) ∨ z=a+(h-1) by omega with rfl|rfl
        · exact f.guardB.1
        exact f.guardB.2),
      Gap.add _ (l:=a+h) (j:=a+(h+1)) (by omega) (by omega),
      pop0 (l:=a+h) (by intro z j v;rw [show z=a+h by omega];exact f.gap),
      Gap.add _ (l:=a+(h+1)) (j:=a+(y-1)) (by omega) (by omega),
      popfull (l:=a+(y-1)) (by intro z j v;rw [show z=a+(y-1) by omega];exact f.pre)]
    omega
  have :=f.tail s;omega

theorem Flat.counts (s : Size a c) (f : Flat a c y r P) :
    U a P (c-2)%2=1 ∧ above a P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have :=f.le;have := f.top;have :=f.oddB;have :=f.evenR
  have j:=f.aligned.even (by omega)
  have n : U a P y%2=1 := by
    unfold U
    rw [Gap.add _ (j:=a+(y-1)) (by omega) (by omega),
      popfull (l:=a+(y-1)) (by intro z j v;rw [show z=a+(y-1) by omega];exact f.pre)]
    omega
  have :=f.tail s;omega

theorem Post.free (s : Size a c) (f : Post a c y r P) (l : 0<r) (d : r<y)
    (m : U a P (c-2)%2=0 ∨ r%2=0) : AFree a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.top
  apply LowC.aQuiet s (lowLaw s) (Table.highRule s) f.toFrame (f.prefixB 0 l)
  intro i u e p
  have := f.stock.count (i:=i) s (by omega)
  have n : i=c-2:=by omega
  subst i
  unfold T;rw [f.count s (by omega) (by omega)]
  omega

#print axioms Post.free
end
end NearPass.Switch.Rails
