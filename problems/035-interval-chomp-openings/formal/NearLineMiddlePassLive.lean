import NearLineMiddlePassCommon
namespace NearPass.Wing
open Interval NearRim Band Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Live (a c r : Nat) (P : Board) extends Frame a c P where
  pos : 0<r
  lt : r<c-2
  odd : r%2=1
  zone : ∀ z, P z → z<2*a+(c-2) ∨ 3*a<z ∧ z<3*a+r
  zero : P a
  origin : P (2*a)
  gap : ¬P (2*a+r)
  last : P (2*a-1)
  prev : P (2*a-2)
  bb : above a P%2=1
  left : U a P (c-2)%2=0
  spare : ∃ b, r≤b ∧ b<c-2 ∧ P (a+b) ∧ b%2=1 ∧ ∀ i, r≤i → i<b → ¬P (a+i)
  bstep : pairs P (a+1) (a+r)
  cstep : pairs P (2*a+1) (2*a+r)
  dstep : pairs P (3*a+1) (3*a+r)
  even : pop P (2*a+r) (2*a+(c-2))%2=0

theorem safe (s : Size a c) (f : Frame a c P) (p : P a) (q : P (2*a-2))
    (l : P (2*a-1)) (e : U a P (c-2)%2=0) : AFree a c P := by
  have := s.width;have := s.offset
  apply classify s (lowLaw s) (common s).high f
  · rintro i h ⟨g,_,⟨_,_,_,m,o⟩|⟨_,_,cnt,_⟩⟩
    · exact m.2 0 (by omega) p
    have neq : i≠c-2 := by intro t;subst i;omega
    have v := dPop (a:=a) (c:=c) (l:=a+k a c+i) (r:=2*a) (by omega)
      (by unfold k;omega) (by omega) q
    have n : H a c (cut a c P (2*a-2)) i = 0 := by unfold H at *;omega
    exact popVoid n (by unfold k;omega) (by omega) (survives l (by omega) (by omega))
  intro _ _ h;have := h.shortOdd;omega

theorem lowAttack (s : Size a c) (f : Frame a c P) (o : P (2*a)) (l : P (2*a-1))
    (e : U a P (c-2)%2=0) (w : i<c-2) (q : P (a+i))
    (e' : T a P i%2=1 ∨ i=0 ∧ ∃ b, 0<b ∧ b<c-2 ∧ P (a+b) ∧ b%2=1 ∧
       ∀ j, 0<j → j<b → ¬P (a+j)) :
    goodAt a c off (cut a c P (a+i)) (c-2) := by
  have := s.width;have := s.offset
  let Q := cut a c P (a+i)
  have v : H a c Q (c-2)=1 := popSingle (by unfold k;omega) (by omega)
    (survives l (by omega) (by omega)) (by unfold k;intros;omega)
  have g : U a Q (c-2)+1=U a P (c-2) := dPop (by omega) (by omega) (by omega) q
  have j : T a Q (c-2)=T a P i := by
    unfold T
    rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),pop0 (l:=2*a+i) (by
      intro x l r p;have := p.2;unfold D at this;omega),Nat.add_zero]
    exact cPop (by omega) (by omega)
  apply (lowLaw s _ (f.keep (by omega)) _ (by omega)).mpr
  change LowTest a c Q (c-2)
  refine ⟨by omega,by omega,?_⟩
  rcases e' with d|⟨d,b,t,h,p,k,g⟩
  · have nz : 0<i := by
      by_cases v : i=0
      · rw [v,show T a P 0=0 from pop0 (by intro z l r;omega)] at d;omega
      omega
    exact .inr ⟨survives o (by omega) (by omega),by omega,v,survives l (by omega) (by omega)⟩
  left
  rw [d,show T a P 0=0 from pop0 (by intro z l r;omega)] at j
  refine ⟨j,b,h,⟨survives p (by omega) (by omega),?_⟩,k⟩
  intro y v q
  by_cases m : y=0
  · exact q.2 (.inl (by omega))
  exact g _ (by omega) v q.1

end
end NearPass.Wing
