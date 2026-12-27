import LayoutExit
namespace Rim
open Interval
noncomputable section
variable {a c t x : Nat} {P : Board}

theorem Path.safe (s : Start a c t) (u : Path a c t P) : ¬mark a c P := by
  have h := u.zOdd s
  rintro (k|⟨_,_⟩)
  · exact k (u.toFloor.quiet s.toSize)
  omega

theorem Path.risk (s : Start a c t) (u : Path a c t P) (p : P x) (r : zed a c x) :
    Return a c (Path a c t) (cut a c P x) := by
  have := s.width; have := s.offset
  have f := u.toFloor.sum
  have n := u.nOdd s
  have z := u.zOdd s
  obtain ⟨i,j⟩ := r
  have cutN : N c (cut a c P x)=N c P := cPop (by omega) (by omega)
  have cutZ : Z a c (cut a c P x)+1=Z a c P := dPop (by omega) i j p
  left; right
  rw [sameFlag s.toSize (by omega)]
  omega

theorem Path.fixedReply (s : Start a c t) (u : Path a c t P) (p : P x) (h : fixed a c x) :
    Return a c (Path a c t) (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨e1,_,e3,e4⟩ := u.extremes s
  have v : toe a P=1 := bit1 e3
  have e2 := u.edgeTwo s
  rcases h with l|⟨l,r⟩|⟨l,r⟩|k
  · have g : x=0 ∨ x=1 ∨ x=2 := by omega
    rcases g with rfl|rfl|rfl
    · exact .inl (.inl (pin0 s.toSize u.toFloor))
    · exact solved e4 (by unfold D; omega) (u.special s)
    left; left
    intro g
    rcases pinXY s.toSize u.toFloor (x:=2) (.inr rfl) g with ⟨m,_,_⟩|⟨_,_,m⟩
    · have := (pin2 s.toSize u.toFloor).1
      omega
    omega
  · exact solved e1 (by unfold D; omega) (u.anchor s l r ⟨by omega,by omega⟩ (.inl rfl))
  · by_cases j : x<a
    · exact .inl (.inl (pinQ s.toSize u.toFloor l j (.inl v)))
    by_cases g : x<a+2
    · have b := u.hold (c+2) (by unfold fixed; omega)
      apply solved b (by unfold D; omega)
      rw [swapped]
      exact u.anchor s (by omega) (by omega) ⟨by omega,g⟩ (.inr (by omega))
    exact u.risk s p ⟨by omega,by omega⟩
  subst x
  apply solved u.toFloor.three.2.1 (by unfold D; omega)
  rw [swapped]
  exact u.special s

theorem family (s : Start a c t) : goodAt a c (mark a c) (initial a c) t := by
  have := s.lt; have := s.rt; have := s.width; have := s.offset
  refine ⟨.inl (by omega),?_⟩
  apply strategy (Path a c t) _ (cutBound ..) (firstPath s)
  intro Q b
  refine ⟨b.safe s,?_⟩
  intro x p
  rcases mainCover s b p with h|h|h
  · exact b.fixedReply s p h
  · exact b.risk s p h
  exact mainPair s b p h

theorem translated (s : Size a c) (lo : 15*a≤x+2*c+2) (hi : x+c+6≤15*a) (parity : x%2=1) :
    ∃ t, x+2*c+5=15*a+t ∧ goodAt a c (mark a c) (initial a c) t := by
  refine ⟨x+2*c+5-15*a, by omega,family ⟨s,by omega,by omega,?_⟩⟩
  have := s.odd; omega

#print axioms family
#print axioms translated
end
end Rim
