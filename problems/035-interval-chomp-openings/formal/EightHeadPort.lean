import EightHeadPortPairs
namespace Interval.Eight.Port
open Cube
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
variable {a i j k m n p q r t x y z u v : Nat} {P Q:Board}

theorem edge (lo:31≤a) :
    goal (top a P) ↔ Next.Fedge a (slide (a+9) (Next.track a) P) := by
  have bits (j) (l:j<6) : (top a P).testBit (0+j) ↔
      slide (a+9) (Next.track a) P (a-8+j):=by
    rw [Nat.zero_add,top,Jet.digBit _ _ (show j<7 by omega),slide,
      and_iff_right (show Next.track a (a-8+j) from Or.inr (by omega)),show a+9+(a-8+j)=2*a+1+j by omega]
  have h:=Rear.tracks bits
  rw [show a-8+6=a-2 by omega] at h
  have f:=bits 2 (by decide)
  have p:=bits 0 (by decide)
  have q:=bits 1 (by decide)
  rw [show a-8+2=a-6 by omega] at f
  rw [show a-8+1=a-7 by omega] at q
  rw [Nat.add_zero (a-8)] at p
  rw [goal,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,h,Next.Fedge,←f,←p,←q]
  simp only [Nat.zero_add]
  cases (top a P).testBit 0 <;> cases (top a P).testBit 1 <;>simp

theorem sevenMove (lo:31≤a) (o:a%2=1) (s:Source a P) :
    goodAt a 8 (trigger a) P 7 ↔ Next.Fedge a (slide (a+9) (Next.track a) P) := by
  rw [←edge lo,goodAt,and_iff_right (low s (.inl (by omega)) (by omega))]
  obtain ⟨w,h⟩:=seven (top a P) (Jet.width _ _ _)
  have obs:=start lo o s (i:=7) (by decide) (by decide)
  unfold check7 at h
  dsimp only at h
  split at h
  · exact iff_of_true (obs.play lo (known h)) (by assumption)
  exact iff_of_false (obs.refute lo h) (by assumption)

theorem localLaw (lo:31≤a) (o:a%2=1) :
    Local a 8 (trigger a) (initial a) (a+9) (Next.track a) (Next.Fedge a) := by
  constructor
  · intro P s
    rw [or_iff_right (quiet lo s),←sevenMove lo o s]
    constructor
    · rintro ⟨x,l,w⟩
      by_cases e:x=7
      · subst x;exact w
      exact False.elim (denied lo o s l e w)
    exact fun w=>⟨7,by omega,w⟩
  intro P s i u _
  unfold Next.track hole at u
  let j:=a+9+i-(2*a-32)
  have p:Pair 1 j:=by unfold Pair j;omega
  have v:act a j (a+9+i):=by unfold act slot j;(repeat' split)<;>omega
  exact .inr ⟨1,by omega,(exchange lo o s p v).2.2⟩

#print axioms sevenMove
#print axioms localLaw
end
end Interval.Eight.Port

