import NearLineMiddleSwitchQSix
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Fold Switch


theorem Crest.trigger (s : Size a c) (f : Crest a c t P)
    (l : 0<x) (v : x<c-2)
    (d : (t<x ∧ x%2=1 ∧ x<c-3) ∨ (t=c-5 ∧ (x=t-2 ∨ x=t-1))) :
    Quiet a c P (3*a+x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.oddT;have := f.lim
  intro good
  apply badWin s (f.afterMark s (by omega) (by omega)) _ good.2
  obtain ⟨q,b,o,w⟩ : ∃ q,1≤q ∧ q%2=1 ∧ (q=t ∧ t<x ∧ x%2=1 ∧ x<c-3 ∨
      q=t-2 ∧ t=c-5 ∧ (x=t-2 ∨ x=t-1)) := by
    rcases d with j|j
    · exact ⟨t,by omega,by omega,.inl ⟨rfl,j⟩⟩
    exact ⟨t-2,by omega,by omega,.inr ⟨rfl,j⟩⟩
  have base : ∀ z,3*a+q≤z → z<3*a+(c-2) → (P z ↔ z≠3*a+t) := by
    intro z l v
    refine ⟨fun p r=>f.gap (r ▸ p),fun u=>?_⟩
    by_cases j : 3*a+t<z
    · exact f.suffix _ j v
    have g:=f.hold (by omega)
    rcases show z=3*a+(t-2) ∨ z=3*a+(t-1) by omega with rfl|rfl
    · exact g.1
    exact g.2
  have row : ∀ z,3*a+q≤z → z<3*a+(c-2) →
      (cut a c P (3*a+x) z ↔ z≠3*a+t ∧ z≠3*a+x) := by
    intro z l v;rw [cut,base z l v];unfold D;omega
  have j:=cutCount (P:=P) (l:=3*a+q) (r:=3*a+(c-2)) (x:=3*a+t)
    (by omega) (by omega) base
  have m : pop (cut a c P (3*a+x)) (3*a+q) (3*a+(c-2))+1=pop P (3*a+q) (3*a+(c-2)) :=
    dPop (by omega) (by omega) (by omega) good.1
  refine ⟨q,max t x+1,b,o,by omega,by omega,by omega,by omega,?_⟩
  by_cases h : x=t-1
  · right;refine ⟨by omega,?_⟩
    intro z l v;rw [row z l (by omega)];omega
  left;intro z l v;rw [row z l (by omega)];omega
#print axioms Crest.trigger
end
end NearPass.Index
