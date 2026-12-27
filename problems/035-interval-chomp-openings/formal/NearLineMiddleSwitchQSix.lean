import NearLineMiddleSwitchQTrace
import NearLineMiddlePassFlexBad
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Fold Switch


theorem Flex.afterMark (s : Size a c) (f : Flex a c (a-4) P)
    (l : 3*a-3≤z) (r : z<3*a+(c-2)) : Flex a c (a-4) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  refine ⟨⟨f.toFrame.keep (by omega),f.lo,f.hi,f.odd,
    fun x j v=>survives (f.fullB _ j v) (by omega) (by omega),?_,?_⟩,
    f.wide,fun p=>f.pin p.1,fun x p=>f.roof _ p.1⟩
  · intro x j v;rw [cut,f.fullC x j v];unfold D;omega
  intro x j v h
  exact survives (f.fullD _ j v h) (by omega) (by omega)

theorem Crest.duet (s : Size a c) (tall : Tall a c) (f : Crest a c t P) :
    Band.pair a c P (3*a-3) (3*a-2) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.oddT;have := f.lim
  let Q:=duo a c P (3*a-3) (3*a-2)
  have g : Flex a c (a-4) Q := (f.afterMark s (by omega) (by omega)).afterMark s (by omega) (by omega)
  have row : ∀ z,3*a≤z → z<3*a+(c-2) → (Q z ↔ P z) :=
    fun z l v=>(duoSame (by omega) (by omega) (by omega) (by omega))
  apply both f.zed f.pen (by omega) (by omega) (by omega)
  apply tall.four (P:=Q)
  · exact ⟨g,fun p=>p.1.2 (.inl rfl),fun p=>p.2 (.inl rfl),(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.last,fun _ p=>f.noTip p.1.1⟩
  · exact Trace.byEq (f.run s) row
  rintro ⟨q,v,l,d,b,u,e,p,k⟩
  apply f.notBad s
  refine ⟨q,v,l,d,b,u,e,?_,?_⟩
  · rw [popEq (Q:=Q) (fun z l' h=> (row z (by omega) h).symm)]; exact p
  rcases k with m|⟨j,m⟩
  · exact .inl (fun z l' h=>(row z (by omega) (by omega)).symm.trans (m _ l' h))
  exact .inr ⟨j,fun z l' h=>(row z (by omega) (by omega)).symm.trans (m _ l' h)⟩

theorem Crest.lowerToSix (s : Size a c) (tall : Tall a c) (f : Crest a c t P)
    (l : t<x) (v : x<c-2) (e : x%2=0 ∨ x=c-3) : Quiet a c P (3*a+x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.oddT;have := f.lim
  let Q:=duo a c P (3*a+x) (3*a-3)
  have g : Flex a c (a-4) Q := (f.afterMark s (by omega) (by omega)).afterMark s (by omega) (by omega)
  apply refute (y:=3*a-3)
  refine ⟨survives f.zed (by omega) (by omega),?_⟩
  apply tall.six g (fun p=>p.2 (.inl rfl)) ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pen) ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.last)
    (fun p=>f.noTip p.1.1)
  apply f.trace s l v e
  intro z l v; unfold Q;rw [duoEq];apply and_congr_right;intro _;unfold D;omega
#print axioms Crest.lowerToSix
#print axioms Crest.duet
end
end NearPass.Index
