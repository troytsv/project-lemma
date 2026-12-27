import NearLineMiddleAnchorPenTrailClose
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Shell (a c l : Nat) (P : Board) extends Seed a c l P where
  tail : pop P (2*a+(c-3)) (3*a-2)%2=0
  edge : P (2*a+(c-3)) → P (2*a+(c-2))
  top : P (2*a+k a c+1) → P (3*a-4) → P (3*a-5)
  bound : ∀ z, P z → z<3*a-2 ∨ (3*a+k a c+l≤z ∧ z<4*a-4)

theorem Quiet.shell (f : Quiet a c l P) : Shell a c l P :=
  ⟨f.toSeed,f.even,f.edge,f.top,fun z p => .inl (f.bound z p)⟩

theorem Active.shell (s : Size a c) (f : Active a c l i P) : Shell a c l P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have := f.left;have := f.right;have := f.parity
  have h : ∀ z, 2*a+(c-3)≤z → z<3*a → (P z ↔ z<3*a-3 ∧ z≠2*a+i) := by
    intro z b u;obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤z)
    rw [f.tail x (by omega) (by omega)];omega
  refine ⟨f.toSeed,?_,fun _ => (h _ (by omega) (by omega)).mpr (by omega),
    fun _ _ => (h _ (by omega) (by omega)).mpr (by omega),?_⟩
  · have d : pop P (2*a+(c-3)) (3*a-3)+1=3*a-3-(2*a+(c-3)) :=
      Spine.missingCount (i:=2*a+i) (by omega) (by omega)
        (by intro z l u;rw [h _ l (by omega)];omega)
    rw [Gap.add _ (j:=3*a-3) (by omega) (by omega),pop0 (l:=3*a-3)
      (fun z l u p => by have := (h _ (by omega) (by omega)).mp p;omega)]
    omega
  intro z p
  by_cases g : z<3*a-2
  · exact .inl g
  by_cases e : z<3*a
  · have := (h _ (by omega) e).mp p;omega
  have := f.bound z p (by omega);omega

theorem Shell.row (f : Shell a c l P) (b : a≤z) (v : z<2*a) : P z ↔ z≠2*a-2 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le b
  exact f.second x (by omega)

theorem Shell.get (f : Shell a c l P) (b : a≤z) (v : z<2*a) (e : z≠2*a-2) : P z :=
  (f.row b v).mpr e

theorem Shell.atC (f : Shell a c l P) (b : 2*a≤z) (v : z<2*a+(c-3)) :
    P z ↔ z≠2*a+l := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [f.front x (by omega)]; omega

theorem Shell.eb (s : Size a c) (f : Shell a c l P) : above a P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have n : above a P+1=2*a-a :=
    Spine.missingCount (i:=2*a-2) (by omega) (by omega) (fun _ l r => f.row l r)
  omega

theorem Shell.ec (s : Size a c) (f : Shell a c l P) : T a P a%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have n : pop P (2*a) (2*a+(c-3))+1=2*a+(c-3)-2*a :=
    Spine.missingCount (i:=2*a+l) (by omega) (by omega) (fun _ l r => f.atC l r)
  have := f.tail; unfold T
  rw [Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
    Gap.add _ (l:=2*a+(c-3)) (j:=3*a-2) (by omega) (by omega),
    pop0 (l:=3*a-2) (fun z l r p => by have := f.bound z p;omega)]
  omega

theorem Shell.noA (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Shell a c l P) : AFree a c P := by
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

end
end NearPass.Anchor.Pen
