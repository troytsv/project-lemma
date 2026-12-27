import NearLineMiddleSwitchRailTurn
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing

theorem Flat.split (s : Size a c) (f : Flat a c y r P)
    (l : 3≤i) (v : i<r) (o : i%2=1) (g : P (3*a+(i-2)))
    (w : Trace P (3*a) (3*a+(i-2)) 1) :
    Rise a c i y i (duo a c P (a+i) (3*a+(i-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have :=f.le;have := f.top;have :=f.oddB;have :=f.evenR
  have t := f.toPost.drop (j:=3*a+(i-1)) s (by omega) (by omega) v (.inr rfl)
  have b :=w.odd (by omega)
  refine ⟨t,l,o,by omega,by omega,.inl rfl,o,by intro z j w;omega,
    ⟨t.prefixB _ (by omega),t.prefixB _ (by omega)⟩,t.first,?_,?_,fun _=>⟨?_,fun p=>p.2 (.inl rfl)⟩⟩
  · exact (f.aligned.sub (by omega) (by omega) (by omega)).byEq (by omega)
      (fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega)))
  · rw [show min i (i-2)=i-2 by omega]
    exact b.2.byEq (by omega) (fun z j r =>
      by rw [duoEq];apply and_iff_left;unfold D;omega)
  exact ⟨⟨g,by unfold D;omega⟩,by unfold D;omega⟩

theorem Flat.reply (s : Size a c) (f : Flat a c y r P)
    (l : 3≤i) (v : i<r) (o : i%2=1) (p : P (a+i)) :
    Hall.Answer a c (Family a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have :=f.le;have := f.top;have :=f.oddB;have :=f.evenR
  rcases f.line.trim (i:=3*a+(i-1)) (by omega) (by omega) with j|⟨k',_,_,_,_,t,h',g⟩
  · have q := f.prefixB (i-1) (by omega)
    rw [show a+i=a+(i-1)+1 by omega] at p ⊢
    have b:= f.toPost.drop (i:=i-1) (j:=a+(i-1)+1) s (by omega) (by omega) (by omega) (.inl rfl)
    refine again q p (by omega) (by omega) (by omega) (.inr rfl)
      (.inr ⟨y,i-1,b,by omega,by omega,by omega,?_,?_⟩)
    · exact f.aligned.drop (i:=a+(i-1)) (by omega) (fun z l r => duoBefore (by omega) (by omega)) (by omega)
    exact j.byEq (by intro z l r;rw [duoEq];apply and_iff_left;unfold D;omega)
  rw [show 3*a+(i-1)-1=3*a+(i-2) by omega] at t h'
  rw [show k'=1 by omega] at t
  exact .inr ⟨_,⟨g,by unfold D; omega⟩,.inl ⟨_,_,_,f.split s l v o h' t⟩⟩

theorem Flat.outer (s : Size a c) (f : Flat a c y r P)
    (l : 2*a+k a c≤z) (p : P z) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have :=f.le;have := f.top;have :=f.oddB;have :=f.evenR
  apply other s f.toPost (by omega) (by omega) f.line _ l (f.roof _ p) p
  intro i j l u v m g d
  exact .inr ⟨y,r,g,f.low,f.le,f.evenR,
    f.aligned.byEq (by omega) (fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega))),d⟩

#print axioms Flat.reply
end
end NearPass.Switch.Rails
