import NearLineMiddleSwitchQNear
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Fold Switch

theorem Crest.xPair (s : Size a c) (f : Crest a c t P) :
    Quiet a c P (3*a-1) := by
  have := s.width;have := s.offset;have := s.even;have := f.pos;have := f.lim
  let Q := duo a c P (3*a-1) (a+(c-2))
  have bound : ∀ z, Q z → z<2*a+(c-2) ∨ 3*a+(c-2-(c-1))≤z ∧ z<3*a+(c-2) := by
    intro z h
    have := h.1.2;have := h.2;unfold D at *;omega
  have row : ∀ z, 2*a≤z → z<2*a+(c-2) → Q z := by
    intro z l h;exact ⟨⟨f.before s l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  apply refute (y:=a+(c-2))
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  refine (common s).mid (P:=Q) (j:=c-2) (duoFrame f.toFrame (by omega) (by omega)) (by omega)
    (by unfold k;omega) ?_ (fun _ j=>row _ (by omega) (by omega)) bound ?_ ?_ ?_
  · intro z j;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
  · unfold T
    rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),popfull row,
      pop0 (by intro z l h p;have := bound _ p;omega)]
    omega
  · rw [popEq (Q:=P) (fun z j w=>by unfold Q;rw [duoEq,and_iff_left (by unfold D;omega)]),
      Gap.add _ (j:=3*a+1) (by omega) (by omega),
      pop0 (l:=3*a) (by intro z j w; rw [show z=3*a by omega];exact f.zero),
      Gap.add _ (j:=3*a+t) (by omega) (by omega),
      Gap.add _ (l:=3*a+t) (j:=3*a+(t+1)) (by omega) (by omega),
      pop0 (l:=3*a+t) (by intro z j w;rw [show z=3*a+t by omega];exact f.gap),
      popfull (l:=3*a+(t+1)) (by intro z j w; exact f.suffix _ (by omega) w)]
    have := f.oddT
    have := f.start.even (by omega);omega
  rw [pop0 (by intros;omega)]

theorem Crest.lower (s : Size a c) (fl : FlankLaw a c) (run : RunLaw a c)
    (f : Crest a c t P) (l : x<2*a) : Quiet a c P x := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.oddT;have := f.lim
  exact f.noB s (fun j b h d=>run f.toCore b h d ⟨_,by omega,f.run s⟩)
    (fun p=>False.elim (p f.last)) (fun j b h d=>fl f.toFlex (f.notBad s) (by omega) (by omega) d)
    (lastAny s f.toCore f.roof (by omega)) l

#print axioms Crest.lower
#print axioms Crest.xPair
end
end NearPass.Index
