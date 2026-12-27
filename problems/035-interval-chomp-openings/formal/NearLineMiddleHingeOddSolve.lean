import NearLineMiddleHingeOddB
namespace NearPass.Hinge.OddFar
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500


theorem Rack.align (s : Size a c) (h : Rack a c t u P)
    (l : 2*a+1≤x) (r : x+1<2*a+(t-1)) (d : x%2=(2*a+1)%2) :
    Rack a c t u (duo a c P x (x+1)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.smaller;have :=h.even;have :=h.hi;have :=h.aligned
  have same (z) (p : z≤2*a ∨ 2*a+(t-1)≤z) (g : z<3*a) : duo a c P x (x+1) z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  refine ⟨duoFrame h.toFrame (by omega) (by omega),h.low,h.even,h.smaller,h.hi,h.aligned,
    fun _ p =>h.roof _ p.1.1,?_,?_,?_,(same _ (by omega) (by omega)).mpr h.origin,
    (same _ (by omega) (by omega)).mpr h.edge,?_,
    fun i p =>h.small i ⟨p.1,p.2.1.1⟩,fun i p =>h.big i ⟨p.1,p.2.1.1⟩,?_⟩
  · unfold above;rw [popEq (Q:=P) (fun _ _ _ =>same _ (by omega) (by omega))];exact h.eb
  · intro i b;rw [same _ (by omega) (by omega),h.front _ b]
  · intro i b v;rw [same _ (by omega) (by omega),h.back _ b v]
  · exact h.shift.drop (by omega) (fun _ _ _ =>duoBefore (by omega) (by omega)) d
  unfold F;rw [popEq (Q:=P) (fun _ _ _ =>same _ (by omega) (by omega))];exact h.farOdd

theorem Rack.cMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (h : Rack a c t u P)
    (l : 2*a<x) (p : P x) : Answer a c (Rack a c t u) (cut a c P x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.smaller;have :=h.even;have :=h.hi;have :=h.aligned
  have r := h.roof _ p
  have endPair (z) (l : 2*a+k a c≤z) (q : P z) : pair a c P (2*a+(t-1)) z := by
    have := h.roof _ q
    exact Band.both h.edge q (by omega) (by omega) (by omega)
      (Pen.ret s ll hl tl ol (h.ends s l q))
  by_cases b : 2*a+k a c≤x
  · have g :=(endPair _ b p).2
    exact .inl (done g.1 g.2)
  by_cases e : x=2*a+(t-1)
  · subst x
    have := h.farOdd
    obtain ⟨z,d,_,q⟩:=popPoint (show pop P (2*a+k a c) (3*a)≠0 by change F a c P≠0;omega)
    have g :=(endPair _ d q).1
    exact .inl (done g.1 g.2)
  have d : x<2*a+(t-1) := by
    obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤x by omega)
    have :=h.small v ⟨by omega,p⟩;omega
  obtain ⟨i,b,d,e,q,v,j⟩:=h.shift.mate p (by omega) d (by omega)
  exact again q v (by omega) (by omega) (by omega) j (h.align s b d e)

theorem rack (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (h : Rack a c t u P) :
    Loss a c off P := by
  apply solve (Rack a c t u) _ h
  intro Q f
  refine ⟨fun z p => by have :=f.roof _ p;omega,f.free s ll hl,?_⟩
  intro z l p
  by_cases e : 2*a<z
  · exact f.cMove s ll hl tl ol e p
  by_cases j : z=2*a
  · subst z;exact .inl (f.cZero s tl)
  by_cases i : z=a
  · subst z;exact .inl (f.atZero s ll)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le l
  exact .inl (f.bMove s ll hl tl ol (by omega) (by omega) p)

#print axioms rack

end
end NearPass.Hinge.OddFar
