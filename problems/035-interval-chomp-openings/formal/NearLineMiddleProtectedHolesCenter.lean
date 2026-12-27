import NearLineMiddleProtectedHolesPairs
namespace NearPass.Band.Holes
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z d w v h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem capW (s : Size a c) (pl : ProtectedLaw a c) (u : Shape a c d P)
    (l : c-2<i) (r : i≤a-3) :
    pair a c P (a+(c-2)) (a+i) := by
  have := s.width;have := s.offset;have := s.even;have := u.oddB s
  have p := u.high (a+(c-2)) (by omega) (by omega)
  have q := u.high (a+i) (by omega) (by omega)
  refine both p q (by omega) (by omega) (by omega) ?_
  let Q := duo a c P (a+(c-2)) (a+i)
  have bd : ∀ z, Q z → z<2*a+(c-2) := by
    intro z h;have := u.bound _ h.1.1;have t := h.1.2;have := h.2;unfold D at this t;omega
  have b : ∀ z, z<2*a+(c-2) → z≠a+(c-2) → z≠a+i → (Q z ↔ P z) :=
    fun _ _ g h=>duoSame (by omega) (by omega) g h
  have b1 := (b (a+1) (by omega) (by omega) (by omega)).mpr u.b1
  refine pl.odd (r:=1) (duoFrame u.toFrame (by omega) (by omega)) bd
    (by omega) (by omega) rfl ?_ (fun h=>u.c1 h.1.1) ?_ ?_ ?_ ?_ ?_ ?_
  · intro j h;rw [show j=0 by omega];exact (b _ (by omega) (by omega) (by omega)).mpr u.c0
  · unfold T;rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
      pop0 (l:=2*a+(c-2)) (by intro z l _ p;have := bd _ p;omega),Nat.add_zero,
      popEq (Q:=P) (by intro z l h;exact b z h (by omega) (by omega))]
    exact u.early s (by omega) (by omega) (by omega)
  · have h := duoCount (a:=a) p q (by omega) (l:=a) (r:=2*a)
      (by omega) (by omega) (by omega) (by omega) (by omega) c
    unfold above at *;omega
  · unfold U;rw [popEq (Q:=P) (by intro z l h;exact b z (by omega) (by omega) (by omega))]
    exact u.lowEven s
  · exact (b _ (by omega) (by omega) (by omega)).mpr (u.high _ (by omega) (by omega))
  · exact (b _ (by omega) (by omega) (by omega)).mpr (u.high _ (by omega) (by omega))
  intro y l h p v
  by_cases t : 1<y
  · exact False.elim (v 1 (by omega) t b1)
  omega

theorem center (s : Size a c) (pl : ProtectedLaw a c) (u : Shape a c d P)
    (l : c-2≤i) (r : i≤a-3) : ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width;have := s.offset
  by_cases m : i=c-2
  · subst i;exact fun h=>(recursion.mp h).2 ⟨_,(capW s pl u (i:=c-1) (by omega) (by omega)).1⟩
  exact fun h=>(recursion.mp h).2 ⟨_,(capW s pl u (i:=i) (by omega) r).2⟩

theorem zero (s : Size a c) (hh : HallLaw a c) (u : Shape a c d P) :
    ¬Loss a c off (cut a c P (2*a)) := by
  have := s.width;have := s.offset
  have w := u.high (a+2*(c-1)) (by omega) (by omega)
  have b := u.oddB s
  apply done (survives w (by omega) (by omega))
  let Q := duo a c P (2*a) (a+2*(c-1))
  have bd : ∀ z, Q z → z<2*a+2*(c-1) := by
    intro z h;have := u.bound _ h.1.1;have := h.2;unfold D at this;omega
  refine hh.near (P:=Q) (duoFrame u.toFrame (by omega) (by omega))
    (fun z h=>by have := bd z h;unfold k;omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.b0)
    (fun h=>h.1.2 (.inl rfl)) ?_ ?_
  · have h := dPop (a:=a) (c:=c) (l:=a) (r:=2*a)
      (by omega) (by omega) (by omega) (survives (a:=a) (c:=c) (x:=2*a) w (by omega) (by omega))
    rw [cPop (x:=2*a) (by omega) (by omega)] at h
    unfold above at *;unfold Q duo;omega
  have h := dPop (a:=a) (c:=c) (l:=2*a) (r:=2*a+2*(c-1)) (by omega)
    (by omega) (by omega) u.c0
  have e := u.early s (t:=2*(c-1)) (by omega) (by omega) (by omega)
  unfold T at *;rw [Gap.add _ (j:=2*a+2*(c-1)) (by omega) (by omega),
    pop0 (l:=2*a+2*(c-1)) (by intro z l _ p;have := bd _ p;omega),Nat.add_zero]
  unfold Q duo;rw [cPop (by omega) (by omega)];omega

#print axioms center
#print axioms zero
end
end NearPass.Band.Holes
