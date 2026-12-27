import NearLineMiddleProtectedHingeOutside
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open OddFar

theorem Split.outside (s : Size a c) (u : Split a c r P) (g : Neutral a c P)
    (p : P x) (q : P y) (ne : x≠y) (d : z=x ∨ z=y) (e : External a c r x y)
    (f : Shifted a c P → 2*a+k a c≤x → x<3*a → FitFar a c x y) :
    Answer a c (GuardedSplit a c r) (cut a c P z) := by
  have := s.width;have := s.offset;have := u.top;have := u.odd;have := s.odd;have := s.even
  have ke : k a c=a+1-c := rfl
  have aStyle := u.stylePair s p q ne e f
  unfold External at e
  let Q:=duo a c P x y
  have b (z : Nat) (j : z<2*a+(r+1)) : Q z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  have cen : pop Q (a+(c-2)) (a+2*(c-1))=pop P (a+(c-2)) (a+2*(c-1)) :=
    popEq (fun _ _ _=>b _ (by omega))
  refine Anchor.again p q ne (by omega) (by omega) d
    ⟨⟨duoFrame u.toFrame (by omega) (by omega),u.pos,u.odd,u.top,fun _ h=>(b _ (by omega)).mpr (u.row _ h),
      u.bp.byEq (by omega) (fun _ _ _=>b _ (by omega)),fun _ h v=>(b _ (by omega)).mpr (u.high _ h v),
      cen.symm ▸ u.center,fun _ h=>(b _ (by omega)).mpr (u.cols _ h),fun v=>u.gap v.1.1,?_,?_,
      fun _ v=>u.bound _ v.1.1,aStyle⟩,g.same (fun _ _ _=>b _ (by omega)) (fun _ p=>p.1.1)⟩
  · intro z h v m;rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),u.cp _ h v m]
    exact and_congr_right (fun _=>by omega)
  intro z h v m;rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),u.strip _ h v m]
  exact and_congr_right (fun _=>by omega)

theorem Split.upper (s : Size a c) (u : Split a c r P) (g : Neutral a c P)
    (p : P x) (h : 2*a+r<x) : Answer a c (GuardedSplit a c r) (cut a c P x) := by
  have := s.width;have := s.offset;have := u.top;have := u.odd;have := s.odd;have := s.even
  have ke : k a c=a+1-c := rfl
  by_cases d : 3*a≤x
  · obtain ⟨j,b,v,y,q,t,m⟩:=u.strip.mate p d (u.bound _ p) (by omega)
    exact u.outside s g q t (by omega) m (.inr (.inr (by omega))) (by intros;omega)
  by_cases l : x<2*a+k a c
  · obtain ⟨j,b,v,y,q,t,m⟩:=u.cp.mate p (by omega) l (by omega)
    exact u.outside s g q t (by omega) m (.inl (by omega)) (by intros;omega)
  by_cases t : Shifted a c P
  · have y : x≠2*a+k a c := fun v=>t.zero (v ▸ p)
    have o : x≠3*a-4 := fun v=>t.empty (v ▸ p)
    have n : x≠3*a-3 := fun v=>t.next (v ▸ p)
    by_cases w : x<3*a-4
    · obtain ⟨j,b,v,y,q,t,m⟩:=t.block.mate p (by omega) w (by omega)
      exact u.outside s g q t (by omega) m (.inr (.inl (by omega))) (fun _ _ _=>.inl (by omega))
    have k : P (3*a-2) ∧ P (3*a-1) := by
      rcases (by omega : x=3*a-2 ∨ x=3*a-1) with rfl|rfl
      · exact ⟨p,t.last.mp p⟩
      exact ⟨t.last.mpr p,p⟩
    exact u.outside s g k.1 k.2 (by omega) (by omega) (.inr (.inl (by omega))) (fun _ _ _=>.inr ⟨rfl,rfl⟩)
  obtain ⟨y,b,w,q,j⟩:=popOther (by omega) (by omega) p (farEven s u)
  exact u.outside s g p q j.symm (.inl rfl) (.inr (.inl (by omega))) (fun f=>False.elim (t f))

#print axioms Split.upper
end
end NearPass.Hinge
