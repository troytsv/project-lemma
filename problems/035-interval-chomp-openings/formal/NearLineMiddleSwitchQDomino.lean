import NearLineMiddleSwitchQBad
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Fold Switch


theorem Crest.domino (s : Size a c) (f : Crest a c t P)
    (l : 3*a+1≤z) (v : z<3*a+t) (p : P z)
    (safe : t=c-5 → z≠3*a+(t-2) ∧ z≠3*a+(t-1)) :
    Hall.Answer a c (Crest a c t) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.oddT;have := f.lim
  obtain ⟨j,b,d,o,u,w,l⟩:= f.start.mate p l v (by omega)
  apply Anchor.again u w (by omega) (by omega) (by omega) l
  refine ⟨(f.afterMark s (by omega) (by omega)).afterMark s (by omega) (by omega),
    f.pos,f.oddT,f.lim,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.zed,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pen,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.last,
    fun p=>f.noTip p.1.1,fun p=>f.zero p.1.1,?_,fun p=>f.gap p.1.1,
    fun x g e=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.suffix _ g e),?_⟩
  · intro i m k g
    rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),f.start i m k g]
    apply and_congr_right;intro _;omega
  intro t'
  have :=safe t'
  have r :=f.hold t'
  exact ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr r.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr r.2⟩

theorem Crest.lowD (s : Size a c) (tall : Tall a c) (f : Crest a c t P)
    (l : 0<x) (v : x<c-2) (p : P (3*a+x)) :
    Hall.Answer a c (Crest a c t) (cut a c P (3*a+x)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.oddT;have := f.lim
  by_cases z : (t<x ∧ x%2=1 ∧ x<c-3) ∨ (t=c-5 ∧ (x=t-2 ∨ x=t-1))
  · exact .inl (fun n=>f.trigger s l v z ⟨p,n⟩)
  have d : x≠t:=fun e=>f.gap (e ▸ p)
  by_cases e : x<t
  · exact f.domino s (by omega) (by omega) p (by intros;omega)
  exact .inl (fun n=>f.lowerToSix s tall (by omega) v (by omega) ⟨p,n⟩)

#print axioms Crest.lowD
end
end NearPass.Index
