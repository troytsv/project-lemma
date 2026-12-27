import NearLineMiddleSwitchTurn
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine

theorem Third.shift (s : Size a c) (f : Third a c h y r P) :
    pairs P (a+1) (a+(h-2)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  intro z j w e
  by_cases b : a+r≤z
  · exact f.start _ b w (by omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
  rw [Nat.add_assoc];exact iff_of_true (f.prefixB _ (by omega)) (f.prefixB _ (by omega))

theorem Third.trim (s : Size a c) (f : Third a c h y r P)
    (l : 1≤i) (v : i+1<r) (w : i+4≤h) (e : i%2=1) :
    Third a c h y i (duo a c P (a+i) (a+i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  have t := f.toPacket.drop (j:=a+i+1) s (by omega) (by omega) (by omega) (.inl rfl) (by omega)
  refine ⟨t,f.low,f.odd,f.span,f.even,f.top,l,.inr w,e,?_,
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guardB.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guardB.2⟩,fun p=>p.1.2 (.inl rfl),fun p=>f.first p.1.1,
    f.mid.byEq (by omega) (fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega))),
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.2⟩,
    fun p => f.second p.1.1,
    f.endB.byEq (by omega) (fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega))),
    (f.full.keep s (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))).either,fun p=>f.d0 p.1.1,?_,by intro d;omega⟩
  · exact ((f.shift s).sub (by omega) (by omega) (by omega)).drop (i:=a+i)
      (by omega) (fun z l r => duoBefore (by omega) (by omega)) (by omega)
  exact (f.line.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega) (fun z j r =>
    (f.toPacket.afterD s (by omega) (by omega) (by omega) (.inl rfl) (by omega) (by omega)).trans
      (and_iff_left (by omega)))

theorem Third.outer (s : Size a c) (f : Third a c h y r P)
    (l : 2*a+k a c≤z) (p : P z) :
    Hall.Answer a c (Forms a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  have w := f.roof _ p
  by_cases b : z<3*a+min r (h-2)
  · have t := shiftOnly (by omega) (by omega) f.d0 f.line
    apply other s f.toPacket (by omega) (by omega) t _ l b p
    intro i j l u v m g d
    refine .inr (.inr ⟨h,y,r,g,f.low,f.odd,f.span,f.even,f.top,f.pos,f.before,f.parity,
      ?_,    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guardB.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guardB.2⟩,fun p=>f.gap p.1.1,fun p=>f.first p.1.1,
    f.mid.byEq (by omega) (fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega))),
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.2⟩,
    fun p => f.second p.1.1,
    f.endB.byEq (by omega) (fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega))),
    (f.full.keep s (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))).either,fun p=>f.d0 p.1.1,(d.odd (by omega)).2,?_⟩)
    · rcases f.before with z|z
      · intro z j v; omega
      exact f.start.byEq (by omega) (fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega)))
    exact fun v=>⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.tag v).1,fun p=>(f.tag v).2 p.1.1⟩
  have d : r=h:=by omega
  have n : z≠3*a+(h-1):=fun v=>(f.tag d).2 (v ▸ p)
  exact f.special s d (.inr (by omega))

#print axioms Third.outer
end
end NearPass.Switch
