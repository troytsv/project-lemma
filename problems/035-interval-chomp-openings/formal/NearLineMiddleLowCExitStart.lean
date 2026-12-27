import NearLineMiddleLowCExitTrim
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {w g h u a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


structure Start (a c i h : Nat) (P : Board) : Prop extends Frame a c P where
  lo : c-3≤i
  hi : i<k a c
  lim : h<c-2
  odd : h%2=1
  b : ∀ z, a≤z → z<2*a → (P z ↔ z≠2*a-1)
  q : ∀ z, 2*a≤z → (P z ↔ z<2*a+k a c+h ∧ z≠2*a+i)

theorem Start.dock (s : Size a c) (u : Start a c i h P) : Dock a c (c-2) P := by
  have := s.width; have := s.offset;have := s.odd
  have n := cutCount (x:=2*a-1) (by omega) (by omega) u.b
  refine ⟨u.toFrame,.inl rfl,by unfold above;omega,fun t =>
    (u.b _ (by omega) (by omega)).mp t rfl,?_,
    ⟨c-1,by omega,by omega,(u.b _ (by omega) (by omega)).mpr (by omega)⟩,
    .inl ((u.b _ (by omega) (by omega)).mpr (by omega)),
    .inl ⟨rfl,(u.b _ (by omega) (by omega)).mpr (by omega)⟩⟩
  intro z b h e;rw [u.b _ b (by omega),u.b _ (by omega) (by omega)];omega

theorem Start.bound (s : Size a c) (u : Start a c i h P)
    (z : Nat) (p : P z) : z<3*a := by
  have := u.lim;have := s.width;have := s.offset
  by_cases r : z<2*a
  · omega
  have := (u.q _ (by omega)).mp p;unfold k at *;omega

theorem Start.even (s : Size a c) (u : Start a c i h P) : T a P a%2=0 := by
  have := s.offset;have := s.width;have := s.odd;have := s.even
  have := u.odd;have := u.lim;have := u.hi
  have km : k a c=a+1-c := rfl
  have n : pop P (2*a) (2*a+k a c+h)+1=2*a+k a c+h-2*a := by
    apply cutCount (x:=2*a+i) (by omega) (by omega)
    intro z b r;rw [u.q _ b];omega
  unfold T;rw [Gap.add _ (j:=2*a+k a c+h) (by omega) (by omega),
    pop0 (l:=2*a+k a c+h) (by intro z l r p;have := (u.q _ (by omega)).mp p;omega)]
  omega

theorem Start.cAnswer (s : Size a c) (tw : TwoRowsLaw a c)
    (u : Start a c i h P) (l : 2*a≤x) (p : P x) : ¬Loss a c off (cut a c P x) := by
  have := s.width; have := s.offset; have := s.even;have := s.odd
  have := u.lim;have := u.odd;have := u.lo;have := u.hi
  have km : k a c=a+1-c := rfl
  have p0 := (u.q (2*a) (by omega)).mpr (by omega)
  have p1 := (u.q (2*a+1) (by omega)).mpr (by omega)
  have n := (u.dock s).n
  have o := u.even s
  refine pairByZero s tw u.toFrame (u.bound s) p0 p1 n o ?_ l p
  let Q := duo a c P (2*a) (2*a+1)
  have d : T a Q a+2=T a P a := cutTwo s p0 p1
  have t : L a c Q + 1=2*a+k a c-(2*a+2) := by
    unfold L;rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),
      pop0 (r:=2*a+2) (by intro z b r p;have := (cutBoth s b (by omega)).mp p;omega),
      Nat.zero_add]
    apply cutCount (x:=2*a+i) (by omega) (by omega)
    intro z b r;unfold Q;rw [cutBoth s (by omega) (by omega),u.q _ (by omega)];omega
  change Two.Valid a c Q
  refine .inl ⟨bothN s n,by omega,fun _ _ _ => ⟨?_,fun h => by have := h.1;omega⟩⟩
  intro j b r y w
  have len : Two.V a c Q j=h-j := by
    unfold Two.V;rw [betweenPop (i:=2*a+k a c+j) (j:=2*a+k a c+h) (by omega) (by omega) ?_]
    · omega
    intro z b r;unfold Q;rw [cutBoth s (by omega) r,u.q _ (by omega)];omega
  have t' : T a Q j=2*a+j-(2*a+2) := by
    apply betweenPop (by omega) (by omega)
    intro z b r;unfold Q;rw [cutBoth s b (by omega),u.q _ b];omega
  omega

#print axioms Start.cAnswer

end
end NearPass.LowC
