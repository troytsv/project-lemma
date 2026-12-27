import NearLineMiddleProtectedHingeMidClose
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open OddFar

theorem Split.zero (s : Size a c) (tl : TwoRowsLaw a c) (u : Split a c r P) :
    ¬Loss a c off (cut a c P (2*a)) := by
  have := s.width;have := s.offset;have := u.top;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  let Q := cut a c P (2*a)
  have f : Rows a c Q := by
    refine ⟨u.toFrame.keep (by omega),?_,survives (u.row 0 (by omega)) (by omega) (by omega),
      fun h=>h.2 (.inl rfl)⟩
    intro z p;have := u.bound _ p.1;have := p.2;unfold D at this;omega
  have n : above a Q=above a P := cPop (by omega) (by omega)
  have j : L a c Q+1=T a P (k a c) := dPop (by omega) (by omega) (by omega) (u.cols 0 u.pos)
  have := u.total s
  have := nearOdd (i:=k a c) s u (by omega) (by omega) (by omega)
  intro y;rcases (tl f).mp y with v|v
  · have := v.evenB;omega
  have := v.2.1;omega

def External (a c r x y : Nat) :=
  (2*a+(r+1)≤x ∧ x+1<2*a+k a c ∧ x%2=0 ∧ y=x+1) ∨
  (2*a+k a c≤x ∧ x<3*a ∧ 2*a+k a c≤y ∧ y<3*a) ∨
  (3*a≤x ∧ x+1<3*a+(r-1) ∧ x%2=3*a%2 ∧ y=x+1)

def FitFar (a c x y : Nat) :=
  (2*a+k a c+1≤x ∧ x+1<3*a-4 ∧ x%2=(2*a+k a c+1)%2 ∧ y=x+1) ∨
  (x=3*a-2 ∧ y=3*a-1)

theorem Split.stylePair (s : Size a c) (u : Split a c r P) (p : P x) (q : P y)
    (ne : x≠y) (e : External a c r x y)
    (f : Shifted a c P → 2*a+k a c≤x → x<3*a → FitFar a c x y) :
    Style a c r (duo a c P x y) := by
  have := s.width;have := s.offset;have := u.top;have := u.odd;have := s.odd;have := s.even
  have ke : k a c=a+1-c := rfl
  unfold External at e
  let Q:=duo a c P x y
  have b (z : Nat) (j : z<2*a) : Q z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  rcases u.style with m|m|m
  · exact .inl (fun z j k p=>m _ j k p.1.1)
  · have k : (x<2*a+k a c ∨ 3*a≤x) ∨ FitFar a c x y := by
      by_cases h : x<2*a+k a c ∨ 3*a≤x
      · exact .inl h
      exact .inr (f m (by omega) (by omega))
    unfold FitFar at k
    refine .inr (.inl ⟨fun p=>m.zero p.1.1,?_,fun p=>m.empty p.1.1,fun p=>m.next p.1.1,?_,
      m.center.byEq (by omega) (fun z h d=>b _ (by omega)),
      fun p i h=>(b _ (by omega)).mpr (m.full p.1.1 _ h)⟩)
    · intro z j d o;rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),m.block _ j d o]
      exact and_congr_right (fun _=>by omega)
    rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),m.last]
    exact and_congr_right (fun _=>by omega)
  obtain ⟨j,h,d⟩:=m.absent
  refine .inr (.inr ⟨⟨j,h,fun p=>d p.1.1⟩,?_,fun p=>⟨(m.edge p.1.1).1,
    fun t=>(m.edge p.1.1).2.1 t.1.1,(b _ (by omega)).mpr (m.edge p.1.1).2.2⟩,
    fun z h d p=>m.roof _ h d p.1.1⟩)
  have := m.even
  by_cases d : 2*a+k a c≤x ∧ x<3*a
  · have n : Anchor.far a c Q+2=Anchor.far a c P := duoCount p q ne
      (by omega) (by omega) (by omega) (by omega) (by omega) c
    change Anchor.far a c Q%2=0;omega
  have n : Anchor.far a c Q=Anchor.far a c P :=
    popEq (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
  exact n.symm ▸ m.even

#print axioms Split.zero
#print axioms Split.stylePair
end
end NearPass.Hinge
