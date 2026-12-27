import NearLineMiddlePassSplit
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem smallEnd (s : Size a c) (f : Core a c (a-4) P) (v : ¬P (3*a-2)) (w : ¬P (3*a-3)) :
    Quiet a c P (2*a+(c-3)) := by
  have := s.width;have := s.offset
  apply refute (y:=2*a-1)
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply exit2Small s (lowLaw s) (Table.highRule s) (Table.prot s) (Table.double s)
    (duoFrame f.toFrame (by omega) (by omega))
  · intro z l h;change duo a c P _ _ z ↔ _
    rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ l h)];omega
  intro z l;change duo a c P _ _ z ↔ _
  rw [duoEq];unfold D
  by_cases h : z<3*a-3
  · rw [f.fullC _ l h];omega
  constructor
  · intro p;have := p.2;have : z≠3*a-2 := fun n=>v (n ▸ p.1)
    have : z≠3*a-3 := fun n=>w (n ▸ p.1)
    have := f.noD s p.1 (by omega) (by omega)
    omega
  omega

theorem Chip.align {tip : Bool} (f : Chip a c i n t tip P) (d : P (3*a)) (ev : t%2=0) :
    pairs P (3*a) (3*a+t) := by
  have := f.edge
  have g : ∀ z, 3*a≤z → z<3*a+t → P z := by
    intro z l h
    by_cases e : z=3*a
    · exact e.symm ▸ d
    exact (f.gap _ (by omega) (by omega)).mpr (by omega)
  exact fun _ l h ev'=>iff_of_true (g _ l h) (g _ (by omega) (by omega))

theorem Chip.dense {tip : Bool} (s : Size a c) (law : Hinge.GuardedLaw a c)
    (f : Chip a c i n t tip P) (d : P (3*a)) (v : ¬P (3*a-3)) (w : P (3*a-2) ↔ P (3*a-1))
    (u : t+1<c-2) (o : t%2=0) : Quiet a c P (2*a+(t+1)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := f.pos;have := f.hi;have := f.odd
  have gap : ¬P (3*a+t) := fun p=>(f.gap _ (by omega) (by omega)).mp p rfl
  have m := f.align d o
  by_cases b : i=a-4
  · subst i; exact hingeEnd s f.toCore law v w (by omega) u (by omega) gap m
  by_cases e : t=c-4
  · subst t
    rw [show c-4+1=c-3 by omega]
    exact refute (f.extended s (pen s) (by omega) f.limit v w m gap)
  exact refute (f.pen s (pen s) (by omega) (by omega) v (by omega))

theorem intoFringe (s : Size a c) (fr : FringeLaw a c) (f : Chip a c (a-4) 4 t false P)
    (u : t≤c-8) (o : t%2=0) :
    Quiet a c P (2*a+(t+1)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := f.pos
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a+(t+1)) (2*a+k a c)
  apply refute (y:=2*a+k a c)
  refine ⟨survives ((f.fullC _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega),?_⟩
  apply fr (P:=Q) (l:=t+1)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,by omega,
    fun _ l h=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.fullB _ l h),?_,?_⟩
  · intro z j h;unfold Q;rw [duoBefore (by omega) (by omega)]
    by_cases v : z<3*a-3
    · rw [f.fullC _ j v];omega
    
    have z1 : ¬P (3*a-3) := f.stamp.not .z rfl
    have z2 : ¬P (3*a-2) := f.stamp.not .y rfl
    have z3 : P (3*a-1) := f.stamp.has .x rfl
    exact ⟨by rintro ⟨p,_⟩;have : z≠3*a-3 := fun e=>z1 (e ▸ p);have : z≠3*a-2 := fun e=>z2 (e ▸ p);omega,
      by intro y; exact ⟨(show z=3*a-1 by omega).symm ▸ z3,by omega⟩⟩
  intro z j;unfold Q;rw [duoEq];unfold D
  constructor
  · intro p
    have : z≠3*a := fun e=>f.deck.origin (e ▸ p.1)
    have : z≠3*a+t := fun e=>(f.gap _ (by omega) (by omega)).mp (e ▸ p.1) rfl
    omega
  intro p;exact ⟨(f.gap _ (by omega) (by omega)).mpr (by omega),by omega⟩

end
end NearPass.Index
