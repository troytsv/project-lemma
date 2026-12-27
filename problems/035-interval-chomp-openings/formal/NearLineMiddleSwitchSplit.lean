import NearLineMiddleSwitchDual
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine

theorem Dual.split (s : Size a c) (f : Dual a c y r P)
    (l : 3≤i) (v : i<r) (u : i<y-1) (o : i%2=1) (g : P (3*a+(i-2)))
    (w : Trace P (3*a) (3*a+(i-2)) 1) :
    Third a c i y i (duo a c P (a+i) (3*a+(i-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have t := f.toPacket.drop (j:=3*a+(i-1)) s (by omega) (by omega) v (.inr rfl) (by omega)
  have b := w.odd (by omega)
  have d : ¬duo a c P (a+i) (3*a+(i-1)) (a+i) := fun p => p.1.2 (.inl rfl)
  refine ⟨t,l,o,by omega,f.even,by omega,by omega,.inl rfl,o,by intro z j r;omega,
    ⟨t.prefixB _ (by omega),t.prefixB _ (by omega)⟩,d,d,?_,
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1,
     (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.2⟩,
    fun p => f.gap p.1.1,
    f.shifted.byEq (by omega) (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega)),
    (f.full.keep s (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))).either,fun p=>b.1 p.1.1,?_,fun _=>⟨?_,fun p=>p.2 (.inl rfl)⟩⟩
  · exact (f.aligned.sub (by omega) (by omega) (by omega)).byEq (by omega)
      (fun z j w => duoSame (by omega) (by omega) (by omega) (by omega))
  · rw [show min i (i-2)=i-2 by omega]
    exact b.2.byEq (by omega) (fun z j r =>
      (f.toPacket.afterD s (by omega) (by omega) v (.inr rfl) (by omega) (by omega)).trans
        (and_iff_left (by omega)))
  exact (f.toPacket.afterD s (by omega) (by omega) v (.inr rfl) (by omega) (by omega)).mpr
    ⟨g,by omega⟩

theorem Dual.reply (s : Size a c) (f : Dual a c y r P)
    (l : 3≤i) (v : i<r) (u : i<y-1) (o : i%2=1) (p : P (a+i)) :
    Hall.Answer a c (Forms a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  obtain ⟨t,b,w,_⟩:=f.strip
  have d : i-1≤t := by rcases b with z|⟨_,z,_⟩ <;> omega
  rcases w.trim (i:=3*a+(i-1)) (by omega) (by omega) with j|⟨k',_,_,_,_,t,h',g⟩
  · have q := f.prefixB (i-1) (by omega)
    rw [show a+i=a+(i-1)+1 by omega] at p ⊢
    exact again q p (by omega) (by omega) (by omega) (.inr rfl)
      (.inr (.inl ⟨_,_,f.shorter s (by omega) (by omega) (by omega) (by omega) j⟩))
  rw [show 3*a+(i-1)-1=3*a+(i-2) by omega] at t h'
  rw [show k'=1 by omega] at t
  exact .inr ⟨_,⟨g,by unfold D; omega⟩,
    .inr (.inr ⟨_,_,_,f.split s (by omega) (by omega) (by omega) (by omega) h' t⟩)⟩

#print axioms Dual.reply
end
end NearPass.Switch
