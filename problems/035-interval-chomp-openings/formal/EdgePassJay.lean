import EdgePassDefs
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

theorem jayStay (s : Size a c) (h : a-3≤x) (k : ¬Jay a c x) :
    jCount a c (cut a c P x)=jCount a c P := by
  have := s.width; have := s.offset
  unfold Jay at k
  exact cPop (by omega) (by omega)

theorem jayClear (s : Size a c) (k : x≤c+2) :
    jCount a c (cut a c P x)=0 := by
  have := s.width; have := s.offset
  apply pop0
  intro y l r d
  exact d.2 (by unfold D; omega)

theorem jayO (s : Size a c) (d : Shut a c P) (n : jCount a c P≠0) :
    P (c+1) ∧ P (c+2) := by
  have := s.width; have := s.offset
  obtain ⟨x,l,r,p⟩ := popPoint n
  exact ⟨d _ x (.inl (by omega)) p (by unfold D; omega),d _ x (.inl (by omega)) p (by unfold D; omega)⟩

theorem jayExit (s : Size a c) (d : Shut a c P) (o : O a c P≠0) :
    ∃ y, low a c y ∧ P y ∧ jCount a c (cut a c P y)=0 := by
  have := s.width; have := s.offset
  by_cases t : jCount a c P=0
  · obtain ⟨x,l,r,p⟩ := popPoint o
    exact ⟨_,⟨l,r⟩,p,voidCut t⟩
  exact ⟨c+1,⟨by omega,by omega⟩,(jayO s d t).1,jayClear s (by omega)⟩

theorem simple (s : Size a c) (z : ∀ x, P x → plain a c x ∨ Jay a c x)
    (k : jCount a c P=0) : ∀ x, P x → plain a c x := by
  have := s.offset
  intro x p; rcases z x p with d|⟨l,r⟩
  · exact d
  exact False.elim (popVoid k l r p)

theorem restoreJay (s : Size a c) (z : Jay a c x) (p : P x) (e : jCount a c P%2=0) :
    ∃ y, Jay a c y ∧ cut a c P x y ∧ jCount a c (duo a c P x y)%2=0 := by
  have := s.width; have := s.offset
  have m : jCount a c (cut a c P x)+1=jCount a c P := dPop (by have := z.1; omega) z.1 z.2 p
  obtain ⟨y,l,r,d⟩ := popPoint (show jCount a c (cut a c P x)≠0 by omega)
  have g : jCount a c (duo a c P x y)+1=jCount a c (cut a c P x) := dPop (by omega) l r d
  exact ⟨_,⟨l,r⟩,d,by omega⟩
end
end EdgePass
