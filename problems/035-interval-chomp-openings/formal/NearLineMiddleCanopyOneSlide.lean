import NearLineMiddleCanopyOnePointClose
namespace NearPass.Index.Single
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Anchor.Pen

/-- Replace the usual adjacent pair by c−3 and c−1 with a hole between. -/
structure Slide (a c l : Nat) (P : Board) extends Seed a c l P where
  left : P (2*a+(c-3))
  miss : ¬ P (2*a+(c-2))
  right : P (2*a+(c-1))
  tail : pop P (2*a+(c-3)) (3*a-2)%2=0
  top : P (2*a+k a c+1) → P (3*a-4) → P (3*a-5)
  bound : ∀ z, P z → z<3*a-2

theorem Slide.row (f : Slide a c l P) (b : a≤z) (v : z<2*a) : P z ↔ z≠2*a-2 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le b
  exact f.second x (by omega)

theorem Slide.get (f : Slide a c l P) (b : a≤z) (v : z<2*a) (e : z≠2*a-2) : P z :=
  (f.row b v).mpr e

theorem Slide.atC (f : Slide a c l P) (b : 2*a≤z) (v : z<2*a+(c-3)) :
    P z ↔ z≠2*a+l := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [f.front x (by omega)]; omega

theorem Slide.eb (s : Size a c) (f : Slide a c l P) : above a P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have n : above a P+1=2*a-a :=
    Spine.missingCount (i:=2*a-2) (by omega) (by omega) (fun _ l r => f.row l r)
  omega

theorem Slide.ec (s : Size a c) (f : Slide a c l P) : T a P a%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have n : pop P (2*a) (2*a+(c-3))+1=2*a+(c-3)-2*a :=
    Spine.missingCount (i:=2*a+l) (by omega) (by omega) (fun _ l r => f.atC l r)
  have := f.tail; unfold T
  rw [Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
    Gap.add _ (l:=2*a+(c-3)) (j:=3*a-2) (by omega) (by omega),
    pop0 (l:=3*a-2) (fun z l r p => by have := f.bound z p;omega)]
  omega

theorem Slide.noA (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Slide a c l P) : AFree a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  apply LowC.aQuiet s ll hl f.toFrame (f.get (by omega) (by omega) (by omega))
  intro x u n b
  by_cases g : x<c-3
  · have := LowC.oneAt (f.get (z:=2*a-1) (by omega) (by omega) (by omega))
      (l:=a+k a c+x) (r:=2*a) (by omega) (by omega) (by omega) (by omega) n
      (f.get (z:=2*a-3) (by omega) (by omega) (by omega))
    omega
  by_cases e : x=c-3
  · subst x
    have n : T a P (c-3)+1=2*a+(c-3)-2*a :=
      Spine.missingCount (i:=2*a+l) (by omega) (by omega) (fun _ l r => f.atC l r)
    exact .inr (by omega)
  left;unfold U;rw [popfull (fun z l r => f.get l (by omega) (by omega))];omega

theorem Slide.trim (s : Size a c) (f : Slide a c l P) :
    Pen.Quiet a c l (duo a c P (2*a+(c-3)) (2*a+(c-1))) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have t : pop (duo a c P (2*a+(c-3)) (2*a+(c-1))) (2*a+(c-3)) (3*a-2)+2=
      pop P (2*a+(c-3)) (3*a-2) :=
    duoCount f.left f.right (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.tail
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),f.low,f.hi,f.odd,?_,?_⟩,by omega,
    fun p => False.elim (p.1.2 (.inl rfl)),?_,fun z p => f.bound z p.1.1⟩
  · intro i b;rw [duoSame (by omega) (by omega) (by omega) (by omega)];exact f.second _ b
  · intro i b;rw [duoSame (by omega) (by omega) (by omega) (by omega)];exact f.front _ b
  intro p q
  exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.top p.1.1 q.1.1)

#print axioms Slide.trim

end
end NearPass.Index.Single
