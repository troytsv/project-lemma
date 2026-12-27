import NearLineMiddleFlexCSpec
import NearLineMiddlePassDoubleC
import NearLineMiddleFringeComplete
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Flex

theorem one (s : Size a c) (f : Deck a c (a-4) P) (x : P (3*a-1)) :
    Quiet a c P (2*a+1) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a+1) (a+3)
  have g : ∀ z, 2*a≤z → Q z → z=2*a ∨ z=2*a+2 ∨ 2*a+k a c+3≤z ∧ z<3*a := by
    intro z j p
    have : z≠3*a := fun e=>f.origin (e ▸ p.1.1)
    have := p.1.2;have := p.2;unfold D at *;omega
  have m : ∀ z, 2*a+k a c+3≤z → z<3*a → (Q z ↔ z<3*a-4 ∨ z=3*a-1) := by
    intro z j h;unfold Q;rw [duoEq,and_iff_left (by unfold D;omega)]
    by_cases l : z<3*a-3
    · rw [f.fullC _ (by omega) l];omega
    constructor
    · intro p;have : z≠3*a-3 := fun e=>f.blank (e ▸ p)
      have : z≠3*a-2 := fun e=>f.noneY (e ▸ p)
      omega
    intro p;exact (show z=3*a-1 by omega).symm ▸ x
  have z := (m _ (by omega) (by omega)).mpr (Or.inr rfl)
  apply refute (y:=a+3)
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply thirdLaw s (P:=Q)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),?_,
    ⟨⟨f.before s (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨f.before s (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,z,g,?_⟩
  · intro v j h;unfold Q;rw [duoEq,and_iff_right (f.fullB _ j h)];unfold D;omega
  unfold Anchor.far
  rw [Gap.add _ (j:=2*a+k a c+3) (by omega) (by omega),
    pop0 (l:=2*a+k a c) (by intro v j u p;have := g _ (by omega) p;omega),
    Gap.add _ (l:=2*a+k a c+3) (j:=3*a-4) (by omega) (by omega),
    popfull (l:=2*a+k a c+3) (by intro v j u;exact (m _ j (by omega)).mpr (Or.inl u)),
    popSingle (l:=3*a-4) (by omega) (by omega) z
      (by intro v j u p;have := (m _ (by omega) u).mp p;omega)]
  omega

theorem fullFour (s : Size a c) (f : Deck a c (a-4) P) (x : P (3*a-1))
    (pos : 2≤t) (g : ∀ z,3*a<z → z<3*a+t → P z) (n : ¬P (3*a+t))
    (u : t≤c-8) (o : t%2=0) :
    Quiet a c P (2*a+(t+1)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := s.width
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a+(t+1)) (2*a+k a c)
  apply refute (y:=2*a+k a c)
  refine ⟨survives ((f.fullC _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega),?_⟩
  apply fringeLaw s (P:=Q) (l:=t+1)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,by omega,
    fun _ l h=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.fullB _ l h),?_,?_⟩
  · intro z j h;unfold Q;rw [duoBefore (by omega) (by omega)]
    by_cases v : z<3*a-3
    · rw [f.fullC _ j v];omega
    
    have z1 : ¬P (3*a-3) := f.blank
    have z2 : ¬P (3*a-2) := f.noneY
    have z3 : P (3*a-1) := x
    exact ⟨by rintro ⟨p,_⟩;have : z≠3*a-3 := fun e=>z1 (e ▸ p);have : z≠3*a-2 := fun e=>z2 (e ▸ p);omega,
      by intro y; exact ⟨(show z=3*a-1 by omega).symm ▸ z3,by omega⟩⟩
  intro z j;unfold Q;rw [duoEq];unfold D
  constructor
  · intro p
    have : z≠3*a := fun e=>f.origin (e ▸ p.1)
    have : z≠3*a+t := fun e=>n (e ▸ p.1)
    omega
  intro p;exact ⟨g _ (by omega) (by omega),by omega⟩

theorem fullZero (s : Size a c) (law : SpurLaw a c) (f : Deck a c (a-4) P)
    (pos : 2≤l) (g : ∀ z,3*a<z → z<3*a+l → P z) (n : ¬P (3*a+l))
    (x : ¬P (3*a-1)) (e : l%2=0) (u : l≤c-8) :
    Quiet a c P (2*a+(l+1)) := by
  have := s.width;have := s.offset;have := s.even
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a+(l+1)) (3*a-5)
  apply refute (y:=3*a-5)
  refine ⟨survives ((f.fullC _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega),
    law (P:=Q) (h:=l+1) ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,by omega,
      fun _ j h=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.fullB _ j h),?_,?_⟩⟩
  · intro z j h;unfold Q;rw [duoBefore (by omega) (by omega)]
    by_cases y : z<3*a-3
    · rw [f.fullC _ j y];omega
    exact iff_of_false (fun p=>by
      have : z≠3*a-3 := fun t=>f.blank (t ▸ p.1)
      have : z≠3*a-2 := fun t=>f.noneY (t ▸ p.1)
      have : z≠3*a-1 := fun t=>x (t ▸ p.1)
      omega) (by omega)
  intro z j;unfold Q;rw [duoEq];unfold D
  constructor
  · rintro ⟨p,d⟩
    have := f.noD s p j (f.roof _ p)
    have : z≠4*a-5 := fun h=>f.tip rfl (h ▸ p)
    have : z≠3*a+l := fun h=>n (h ▸ p)
    have : z≠3*a := fun h=>f.origin (h ▸ p)
    omega
  rintro (p|p)
  · exact ⟨g _ (by omega) (by omega),by omega⟩
  exact ⟨f.fullD _ (by omega) (by omega) (by omega),by omega⟩

theorem front (s : Size a c) (f : Deck a c i P)
    (g : ∀ z,3*a<z → z<3*a+(c-4) → P z) (n : ¬P (3*a+(c-4))) :
    Quiet a c P (2*a+(c-3)) := by
  have := s.width;have := s.offset
  let Q := duo a c P (2*a+(c-3)) (a+(c-1))
  apply refute (y:=a+(c-1))
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),
    brief s (P:=Q) (duoFrame f.toFrame (by omega) (by omega)) ?_ ?_ ?_⟩
  · intro z j h;unfold Q;rw [duoEq,and_iff_right (f.fullB _ j h)];unfold D;omega
  · intro z j h;unfold Q;rw [duoEq];unfold D
    exact ⟨by rintro ⟨_,_⟩;omega,fun p=>⟨f.before s j (by omega),by omega⟩⟩
  intro z j;unfold Q;rw [duoEq];unfold D
  constructor
  · rintro ⟨p,e⟩
    have : z≠3*a := fun h=>f.origin (h ▸ p)
    have : z≠3*a+(c-4) := fun h=>n (h ▸ p)
    omega
  intro p;exact ⟨g _ (by omega) (by omega),by omega⟩

#print axioms one
#print axioms fullFour
#print axioms fullZero
#print axioms front
end Flex
end
end NearPass.Index
