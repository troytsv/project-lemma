import NearLineMiddleSwitchSpec
import NearLineMiddlePassCommon
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def flat (a : Nat) (P : Board) : Board := fun z=>P z ∧ z<3*a

theorem OddHigh.zone (s : Size a c) (u : OddHigh a c q v P) (z : Nat) (p : P z) :
    z<2*a+(c-1+q) ∨ 3*a+q≤z ∧ z<3*a+(c-1+q) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  by_cases b : 3*a≤z
  · exact .inr (u.roof _ p b)
  by_cases d : 2*a≤z
  · exact .inl ((u.line _ d (by omega)).mp p)
  omega

theorem OddHigh.counts (s : Size a c) (u : OddHigh a c q v P) :
    above a P%2=0 ∧ T a P a%2=0 := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  have n : above a P+1=2*a-a:=cutCount (x:=a+(c-1+q)) (by omega) (by omega) u.row
  unfold T;rw [Gap.add _ (j:=2*a+(c-1+q)) (by omega) (by omega),
    popfull (r:=2*a+(c-1+q)) (by intro z l r;exact (u.line _ l (by omega)).mpr r),
    pop0 (l:=2*a+(c-1+q)) (by intro z l r;rw [u.line _ (by omega) (by omega)];omega)]
  omega

theorem OddHigh.mid (s : Size a c) (u : OddHigh a c q v P) :
    Mid.State a c (c-1+q) (flat a P) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  have f : Frame a c (flat a P) := by
    refine ⟨⟨fun x p=>u.field.1 _ p.1,by intro x l;omega,?_⟩,fun x h p=>⟨u.base x h p,by omega⟩⟩
    intro y h x p d;have := h.2;exact ⟨u.field.2.2 _ h.1 _ p d,by unfold D at d;omega⟩
  have n : above a (flat a P)=above a P:=popEq (by intro z l r;unfold flat;exact and_iff_left (by omega))
  have t : T a (flat a P) a=T a P a:=popEq (by intro z l r;unfold flat;exact and_iff_left (by omega))
  have := u.counts s
  exact ⟨f,by omega,by omega,fun z p=>by have :=u.zone s _ p.1;have := p.2;omega,
    fun z l r=>⟨(u.row _ l (by omega)).mpr (by omega),by omega⟩,
    fun z l r=>⟨(u.row _ (by omega) r).mpr (by omega),by omega⟩,
    fun z l r=>⟨(u.line _ l (by omega)).mpr (by omega),by omega⟩,by omega,by omega,
    by rw [pop0 (by intro z h _ p;have := p.2;omega)],
    by rw [pop0 (by intro z h _ p;have := p.2;omega)]⟩

theorem OddHigh.same (s : Size a c) (u : OddHigh a c q v P) :
    duo a c P x (2*a-1)=duo a c (flat a P) x (2*a-1) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  funext z;apply propext;rw [duoEq,duoEq];unfold flat
  refine ⟨fun w=>⟨⟨w.1,?_⟩,w.2⟩,fun w=>⟨w.1.1,w.2⟩⟩
  have := u.zone s z w.1;have := w.2.2;unfold D at *;omega

#print axioms OddHigh.mid
end
end NearPass.Switch
