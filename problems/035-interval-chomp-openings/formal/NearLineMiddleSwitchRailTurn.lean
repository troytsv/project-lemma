import NearLineMiddleSwitchRailOps
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
theorem Rise.turn (s : Size a c) (f : Rise a c h y r P) (b : r=h) :
    Flat a c y (h-1) (duo a c P (a+(h-1)) (3*a+(h-2))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  have m : Spine.secondPoint a (h-1) (3*a+(h-2)) := .inr (by omega)
  have u:= f.toPost.drop s (by omega) (by omega) (by omega) m
  refine ⟨u,by omega,by omega,by omega,?_,?_⟩
  · intro z l v o
    by_cases d : z=a+(h-1)
    · subst z
      rw [show a+(h-1)+1=a+h by omega]
      exact iff_of_false (fun p=>p.1.2 (.inl rfl)) (fun p=>f.gap p.1.1)
    by_cases t : z<a+(h-1)
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
      rw [Nat.add_assoc];exact iff_of_true (u.prefixB _ (by omega)) (u.prefixB _ (by omega))
    rw [duoSame (by omega) (by omega) (by omega) (by omega),
        duoSame (by omega) (by omega) (by omega) (by omega)]
    exact f.mid _ (by omega) v (by omega)
  have ll:= f.line
  rw [show min r (h-2)=h-2 by omega] at ll
  have tr:= shiftOnly (by omega) (by omega) f.d0 ll
  rw [show 3*a+(h-1)=3*a+(h-2)+1 by omega]
  exact .skip ((tr.weaken (by omega)).byEq (fun z j r =>
    by rw [duoEq];apply and_iff_left;unfold D;omega)) (fun p=>p.2 (.inl rfl))

theorem Rise.special (s : Size a c) (f : Rise a c h y r P)
    (d : r=h) (v : z=a+(h-1) ∨ z=3*a+(h-2)) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  rcases v with rfl|rfl
  · exact .inr ⟨_,⟨(f.tag d).1,by unfold D; omega⟩,.inr ⟨_,_,f.turn s d⟩⟩
  refine .inr ⟨_,survives f.guardB.2 (by omega) (by omega),.inr ⟨y,h-1,?_⟩⟩
  change Flat a c y (h-1) (duo a c P (3*a+(h-2)) (a+(h-1)))
  rw [swapped]; exact f.turn s d

theorem Rise.shift (s : Size a c) (f : Rise a c h y r P) :
    pairs P (a+1) (a+(h-2)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  intro z j w e
  by_cases b : a+r≤z
  · exact f.start _ b w (by omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
  rw [Nat.add_assoc];exact iff_of_true (f.prefixB _ (by omega)) (f.prefixB _ (by omega))

theorem Rise.trim (s : Size a c) (f : Rise a c h y r P)
    (l : 1≤i) (v : i+1<r) (w : i+4≤h) (e : i%2=1) :
    Rise a c h y i (duo a c P (a+i) (a+i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  have t:= f.toPost.drop (j:=a+i+1) s (by omega) (by omega) (by omega) (.inl rfl)
  refine ⟨t,f.low,f.odd,f.span,l,.inr w,e,?_,
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guardB.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guardB.2⟩,fun p=>f.gap p.1.1,
    f.mid.byEq (by omega) (fun z l t=>(duoSame (by omega) (by omega) (by omega) (by omega))),?_,by intro d;omega⟩
  · exact ((f.shift s).sub (by omega) (by omega) (by omega)).drop (i:=a+i)
      (by omega) (fun z l r => duoBefore (by omega) (by omega)) (by omega)
  exact (f.line.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega) (fun z j r =>
    by rw [duoEq];apply and_iff_left;unfold D;omega)
theorem Rise.outer (s : Size a c) (f : Rise a c h y r P)
    (l : 2*a+k a c≤z) (p : P z) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  have w := f.roof _ p
  by_cases b : z<3*a+min r (h-2)
  · have t := shiftOnly (by omega) (by omega) f.d0 f.line
    apply other s f.toPost (by omega) (by omega) t _ l b p
    intro i j l u v m g d
    refine .inl ⟨h,y,r,g,f.low,f.odd,f.span,f.pos,f.before,f.parity,?_,
      ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guardB.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guardB.2⟩,fun p=>f.gap p.1.1,
      f.mid.byEq (by omega) (fun z l t=>(duoSame (by omega) (by omega) (by omega) (by omega))),(d.odd (by omega)).2,?_⟩
    · rcases f.before with z|z
      · intro z j v; omega
      exact f.start.byEq (by omega) (fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega)))
    exact fun v=>⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.tag v).1,fun p=>(f.tag v).2 p.1.1⟩
  have d : r=h:=by omega
  have n : z≠3*a+(h-1):=fun v=>(f.tag d).2 (v ▸ p)
  exact f.special s d (.inr (by omega))


#print axioms Rise.outer
end
end NearPass.Switch.Rails
