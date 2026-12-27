import NearLineMiddlePassSpare
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x : Nat} {P : Board}


theorem firstB (s : Size a c) (b : Tower a c P) (u : lowC a c P≠0) : P a := by
  have := s.width;have := s.offset
  obtain ⟨z,l,j,t⟩ := popPoint u
  exact b.field.2.2 _ t _ (.inr (by omega)) (by unfold D;omega)

theorem extraC (s : Size a c) (u : lowC a c P%2≠bit P (2*a)) :
    ∃ z, 2*a<z ∧ z<2*a+(c-2) ∧ P z := by
  have := s.width;have := s.offset
  apply Classical.byContradiction; intro no
  apply u
  rcases digit P (2*a) with t|t
  · have g : lowC a c P=1 := by
      apply popSingle (by omega) (by omega) t.2
      intro z l j p
      exact Classical.byContradiction fun e=>no ⟨_,by omega,j,p⟩
    rw [g,t.1]
  have g : lowC a c P=0 := by
    apply pop0;intro z l j p
    have : z≠2*a := fun e=>t.2 (e ▸ p)
    exact no ⟨_,by omega,j,p⟩
  rw [g,t.1]

theorem adjustC (s : Size a c) (k : P (2*a-1)) (v : P a)
    (n : ground a P%2=bit P (2*a)) (u : lowB a c P%2=1)
    (w : lowC a c P%2≠bit P (2*a)) : Exit a c P := by
  have := s.width;have := s.offset
  obtain ⟨z,l,j,p⟩ := extraC s w
  have g := calcC s p (Nat.le_of_lt l) j
  have y : lowB a c (cut a c P z)=lowB a c P := cPop (by omega) (by omega)
  have e : bit (cut a c P z) (2*a)=bit P (2*a) := by rw [Rim.bits (by omega),ite_eq_right (by omega)]
  refine ⟨z,p,.inr ⟨survives k (by omega) (by omega),survives v (by omega) (by omega),
    by rw [y,u],by rw [ground_zero (by omega),n,e],?_⟩⟩
  omega

theorem shiftB (s : Size a c) (b : Tower a c P) (k : P (2*a-1))
    (h : ground a P%2=0) (u : lowB a c P%2=0) (w : lowC a c P%2=1)
    (t : ¬P (2*a)) : Exit a c P := by
  have := s.width;have := s.offset
  obtain ⟨z,l,j,p⟩ := extraC s (by rw [bit0 t];omega)
  have q : P (a+1) := b.field.2.2 _ p _ (.inr (by omega)) (by unfold D;omega)
  have := calcB s q (by omega) (by omega)
  have v := firstB s b (by omega)
  have e : bit (cut a c P (a+1)) (2*a)=0 := bit0 (fun r=>t r.1)
  refine ⟨_,q,.inr ⟨survives k (by omega) (by omega),survives v (by omega) (by omega),
    by omega,by rw [ground_zero (by omega),h,e],?_⟩⟩
  rw [e]
  unfold lowC
  rw [pop0 (by
    intro x i j r
    have : x≠2*a := fun e=>t (e ▸ r.1)
    apply r.2;unfold D;omega)]

theorem towerExit (s : Size a c) (b : Tower a c P) (l : WideExit a c P)
    (t : ¬Quiet a c P) : Exit a c P := by
  have := s.width; have := s.offset
  by_cases k : P (2*a-1)
  · by_cases e : lowB a c P%2=0
    · by_cases h : ground a P%2=0
      · by_cases f : lowC a c P%2=0
        · exact removeTop s k h e f
        by_cases r : P (2*a)
        · have v := firstB s b (by omega)
          obtain ⟨x,i,j,p,g⟩ := popOther (l:=a) (Nat.le_refl a) (by omega : a<a+(c-2)) v e
          exact takeOne s v k (b.field.2.2 _ p _ (.inl (by omega)) (by unfold D;omega))
            (by rw [bit1 r];omega)
        exact shiftB s b k h e (by omega) r
      exact trimHigh s b k (by omega) e
    have v := Or.resolve_right l e
    by_cases g : ground a P%2=bit P (2*a)
    · exact adjustC s k v g (by omega) (fun w=>t (.inr ⟨k,v,by omega,g,w⟩))
    by_cases r : P (2*a)
    · rw [bit1 r] at g
      by_cases u : lowC a c P%2=0
      · obtain ⟨z,i,j,p,d⟩ := popOther (l:=2*a) (Nat.le_refl (2*a)) (by omega : 2*a<2*a+(c-2)) r u
        exact takeOne s v k (b.field.2.2 _ p _ (.inl (by omega)) (by unfold D;omega))
          (by rw [bit1 r];omega)
      have f := calcC s r (Nat.le_refl _) (by omega)
      have y : lowB a c (cut a c P (2*a))=lowB a c P := cPop (by omega) (by omega)
      have w : bit (cut a c P (2*a)) (2*a)=0 := bit0 (fun t=>t.2 (.inl rfl))
      exact ⟨_,r,.inr ⟨survives k (by omega) (by omega),survives v (by omega) (by omega),
        by omega,by rw [ground_zero (by omega),w];omega,by omega⟩⟩
    exact useSpare s b v k (by rw [bit0 r] at g;omega) (by omega) r
  exact flatExit s b k t

end
end NearPass
