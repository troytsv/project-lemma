import NearLineMiddleSwitchFixed
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
theorem makeOne (f : Packet a c h P) (l : 1≤h) (v : h≤c-3) (o : h%2=1)
    (e : pairs P (a+h) (a+(c-3))) (d : Trace P (3*a) (3*a+h) 3) (m : Full a c P) :
    One a c h P :=
  ⟨f.toFrame,l,v,o,f.high,f.prefixB,f.lowC,
    fun i b p => ⟨f.offset i b p,f.highC i b p⟩,f.evenC,f.roof,e,d,m⟩

theorem One.shorter (s : Size a c) (f : One a c h P) (l : 0<i) (v : i<h)
    (o : i%2=1) (g : Trace P (3*a) (3*a+i) 3) :
    One a c i (duo a c P (a+i) (a+i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.top; have := f.odd
  refine makeOne (f.toPacket.drop (j:=a+i+1) s f.top l v (.inl rfl) (by omega)) l (by omega) o ?_ ?_ (f.full.keep s (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)))
  · exact ((f.toWing s).bp.sub (by omega) (by omega) (by omega)).drop (i:=a+i)
      (by omega) (fun z l r => duoBefore (by omega) (by omega)) (by omega)
  exact g.byEq (fun z j r =>
    (f.toPacket.afterD s f.top l v (.inl rfl) j r).trans (and_iff_left (by omega)))

theorem One.change (s : Size a c) (f : One a c h P) (l : 2≤i) (v : i<h)
    (o : i%2=0) (g : P (3*a+(i-2))) (w : Trace P (3*a) (3*a+(i-2)) 2) :
    Dual a c i i (duo a c P (a+i) (3*a+(i-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.top; have := f.odd
  have u := f.toPacket.drop (j:=3*a+(i-1)) s f.top (by omega) v (.inr rfl) (by omega)
  have d : ¬duo a c P (a+i) (3*a+(i-1)) (a+i) := fun p => p.1.2 (.inl rfl)
  refine ⟨u.toFrame,l,by omega,by omega,o,o,u.high,u.prefixB,u.lowC,u.highC,u.evenC,u.roof,d,d, ?_,⟨u.prefixB _ (by omega),u.prefixB _ (by omega)⟩
    ,?_,?_,(f.full.keep s (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)))⟩
  · intro z j t e
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
    rw [Nat.add_assoc]; exact iff_of_true (u.prefixB _ (by omega)) (u.prefixB _ (by omega))
  · exact ((f.toWing s).bp.sub (by omega) (by omega) (by omega)).byEq (by omega)
      (fun z j r => duoSame (by omega) (by omega) (by omega) (by omega))

  refine ⟨i-2,.inr ⟨rfl,.inl rfl,?_⟩,?_,?_⟩
  · exact (f.toPacket.afterD s f.top (by omega) v (.inr rfl) (by omega) (by omega)).mpr ⟨g,by omega⟩
  · exact w.byEq (fun z j r =>
      (f.toPacket.afterD s f.top (by omega) v (.inr rfl) j (by omega)).trans (and_iff_left (by omega)))
  intro z l r p;exact p.2 (.inl (by omega))

#print axioms One.change
end
end NearPass.Switch
