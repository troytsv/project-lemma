import NearLineMiddleHingeOddHigh
namespace NearPass.Hinge.OddFar
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500


theorem Rack.prev (s : Size a c) (h : Rack a c t u P) (p : Left a c P i)
    (d : 0<i) (v : i%2=0) : 0<i-1 ∧ P (2*a+(i-1)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.smaller;have :=h.even;have :=h.hi;have :=h.aligned
  have :=h.small _ p
  have e := h.shift (2*a+(i-1)) (by omega) (by omega) (by omega)
  rw [show 2*a+(i-1)+1=2*a+i by omega] at e
  exact ⟨by omega,e.mpr p.2⟩

theorem Rack.cZero (s : Size a c) (tl : TwoRowsLaw a c) (h : Rack a c t u P) :
    won a c (cut a c P (2*a)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.smaller;have :=h.even;have :=h.hi;have :=h.aligned
  have n : above a (cut a c P (2*a))=above a P := cPop (by omega) (by omega)
  have := h.eb
  intro d
  rcases (tl ⟨h.toFrame.keep (by omega),fun z q => h.roof z q.1,
    survives h.zero (by omega) (by omega),fun p => p.2 (.inl rfl)⟩).mp d with z|⟨_,_,_,_,i,f,o,_⟩
  · have :=z.evenB;omega
  have q :=f.mem.2;have w:=q.2;unfold D at w
  have :=f.mem.1
  obtain ⟨l,b⟩ :=h.prev s ⟨f.mem.1,q.1⟩ (by omega) o
  have :=f.least (i-1) ⟨by omega,survives b (by omega) (by omega)⟩;omega

theorem Rack.evenOdd (s : Size a c) (tl : TwoRowsLaw a c) (h : Rack a c t u P)
    (l : 0<y) (r : y<a) (p : P (a+y)) (e : L a c (cut a c P (a+y))%2=0)
    (g : F a c (cut a c P (a+y))%2=1) : won a c (cut a c P (a+y)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.smaller;have :=h.even;have :=h.hi;have :=h.aligned
  let Q:=cut a c P (a+y)
  let R:=cut a c Q (2*a)
  have q : Q (2*a) := survives h.origin (by omega) (by omega)
  have eb : above a Q+1=above a P := dPop (by omega) (by omega) (by omega) p
  have b : above a R=above a Q := cPop (by omega) (by omega)
  have d : L a c R+1=L a c Q := dPop (by omega) (by omega) (by omega) q
  have f : F a c R=F a c Q := cPop (by omega) (by omega)
  have :=h.eb
  change L a c Q%2=0 at e
  change F a c Q%2=1 at g
  apply done q
  apply (tl (P:=R) ⟨(h.toFrame.keep (by omega : a≤a+y)).keep (by omega),
    fun z q => h.roof z q.1.1,
    survives (survives h.zero (by omega) (by omega)) (by omega) (by omega),
    fun p =>p.2 (.inl rfl)⟩).mpr
  refine .inl ⟨by omega,by rw [counts s];omega,?_⟩
  intro i m v
  have q :=m.mem.2;have w:=q.2;unfold D at w
  have j:=q.1.2;unfold D at j
  have :=m.mem.1
  obtain ⟨l,b⟩:=h.prev s ⟨m.mem.1,q.1.1⟩ (by omega) v
  have :=m.least (i-1) ⟨by omega,
    survives (survives b (by omega) (by omega)) (by omega) (by omega)⟩;omega

theorem Rack.bMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (h : Rack a c t u P)
    (l : 0<y) (r : y<a) (p : P (a+y)) : won a c (cut a c P (a+y)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.smaller;have :=h.even;have :=h.hi;have :=h.aligned
  have eb : above a (cut a c P (a+y))+1=above a P := dPop (by omega) (by omega) (by omega) p
  have :=h.eb
  by_cases e : L a c (cut a c P (a+y))%2=1
  · exact Pen.retStop s tl ol (h.toFrame.keep (by omega)) (fun z q => h.roof z q.1)
      (survives h.zero (by omega) (by omega)) (survives h.origin (by omega) (by omega))
      (fun p => h.last s p.1) (by omega) e
      (fun i d r j g => h.strict _ d ⟨r.1,r.2.1⟩ _ ⟨g.1,g.2.1⟩)
  by_cases g : F a c (cut a c P (a+y))%2=1
  · exact h.evenOdd s tl l r p (by omega) g
  have b : u+1<y := by
    by_cases m : u+1<y
    · exact m
    have v := clip s l (by omega) p
    have k' : F a c (cut a c P (a+y))=F a c P := by
      apply fEq s
      intro i;rw [v.right]
      exact ⟨And.left,fun d => ⟨d,by have :=h.big _ d;omega⟩⟩
    exact (g (k'.symm ▸ h.farOdd)).elim
  obtain ⟨_,w⟩:=h.bothHigh s p b r (by omega)
  exact done (survives ((h.front (t-1) (by omega)).mpr (by omega)) (by omega) (by omega))
    (Pen.ret s ll hl tl ol w)

#print axioms Rack.bMove

end
end NearPass.Hinge.OddFar
