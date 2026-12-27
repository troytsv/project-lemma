import UpperPassStrip
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

theorem Fresh.earlyCFull (s : Fresh a c k m P) (f : Pass a c) (u : j<k+1) :
    Win a c (cut a c P (2*a+j)) := by
  have := s.s.arith
  by_cases early : j<k-1
  · exact s.earlyC f early
  apply Play.pick (x:=k+1) ⟨s.allA _ (by omega),by unfold D; omega⟩
  change Lose a c (duo a c P (2*a+j) (k+1))
  rw [swapped]
  have all (i) (l : i<k+1) : P (2*a+i) := s.wholeC _ (by omega) (by omega)
  exact oneAC f s.toBase (by omega) (by omega)
    (by rw [lowFull (fun t h => s.wholeB _ (by omega) (by omega))]; omega)
    (by rw [allWindow s.s all (by omega) (by omega)]; omega) (by omega) (by omega) (all j u)

theorem Input.options (s : Input a c k m P) (f : Pass a c) (v : x<2*a+k+1)
    (p : goodAt a c (fan a) P x) : mark a c (board a c k P) := by
  have := s.s.arith
  have no : ¬Win a c (cut a c P x) := out p.2
  rcases s.legal.1 _ p.1 with l|h
  · exact False.elim (no (replyA f s.toBase (s.high.ready s.s) s.calm l))
  by_cases t : x=a-1
  · subst x; exact False.elim (no (tailOut f s.toBase))
  by_cases high : 2*a≤x
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le high
    exact False.elim (no (s.earlyCFull f (by omega)))
  by_cases w : x=2*a-1
  · subst x; exact .inr ((s.last f).mp p.2)
  have endB := s.wholeB (2*a-1) (by omega) (by omega)
  by_cases z : x=a
  · subst x; exact False.elim (no (zeroB f s.toBase endB))
  by_cases u : a+k+4<x
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+1-c≤x by omega)
    exact False.elim (no (lastHigh f s.toBase endB s.high (by omega) (by omega)))
  by_cases r : a+k≤x
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le r
    exact .inl ((s.fiveAny f).mp ⟨i,by omega,p.2⟩)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a≤x by omega)
  by_cases e : Range k m j
  · exact False.elim (no (s.noB f e))
  exact False.elim (no (s.smallB f (by omega) (by omega) (s.test.mp s.calm) (fun d => e d.2)))

theorem Input.exact (s : Input a c k m P) (f : Pass a c) :
    fan a P ∨ (∃ x, x<2*a+k+1 ∧ goodAt a c (fan a) P x) ↔ mark a c (board a c k P) := by
  have := s.s.arith
  constructor
  · rintro (h|⟨x,v,p⟩)
    · exact False.elim (s.toBase.safe h)
    exact s.options f v p
  rintro (h|h)
  · obtain ⟨i,v,p⟩ := (s.fiveAny f).mpr h
    exact .inr ⟨_,by omega,s.wholeB (a+k+i) (by omega) (by omega),p⟩
  exact .inr ⟨_,by omega,s.wholeB (2*a-1) (by omega) (by omega),(s.last f).mpr h⟩

theorem law (s : Frame a c k m) (f : Pass a c) :
    Local a c (fan a) (second a c) (3*a-c-2) (initial a c) (mark a c) := by
  have := s.arith
  rw [show 3*a-c-2=2*a+k+1 by omega]
  refine ⟨fun _ h => (input s h).exact f,?_⟩
  intro Q h i n _
  unfold initial hole at n
  exact .inr ((input s h).breach f (by omega) (by omega))

#print axioms law

end
end UpperPass
