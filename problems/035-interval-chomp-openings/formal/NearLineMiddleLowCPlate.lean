import NearLineMiddleLowCShort
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


structure Plate (a c l t : Nat) (P : Board) : Prop extends Frame a c P where
  lt : l<c-2
  lo : c-1≤t
  hi : t≤2*c-5
  odd : t%2=1
  low : ∀ i, i<c-2 → P (a+i)
  full : ∀ i, a+k a c≤i → i<2*a → P i
  even : above a P%2=0
  right : ∀ i, 2*a≤i → i<3*a → (P i ↔ i<2*a+t ∧ i≠2*a+l)
  fourth : ∀ i, 3*a≤i → P i → l%2=1 ∧ i+1=3*a+l

theorem Plate.zone (s : Size a c) (u : Plate a c l t P)
    (z : Nat) (p : P z) : z<2*a+k a c ∨ (3*a≤z ∧ z<3*a+k a c) := by
  have := s.width; have := s.offset; have := u.hi; have := u.lt
  by_cases j : 3*a≤z
  · have := u.fourth _ j p; unfold k; omega
  by_cases v : 2*a≤z
  · have := (u.right _ v (by omega)).mp p; unfold k; omega
  omega

theorem Plate.ct (s : Size a c) (u : Plate a c l t P) : T a P a%2=0 := by
  have := s.width; have := s.offset; have := u.hi; have := u.lt; have := u.lo; have := u.odd
  have v : pop P (2*a) (2*a+t)+1=2*a+t-2*a :=
    cutCount (x:=2*a+l) (by omega) (by omega)
      (fun i b h => (u.right _ b (by omega)).trans (and_iff_right h))
  unfold T; rw [Gap.add _ (j:=2*a+t) (by omega) (by omega),
    pop0 (l:=2*a+t) (by intro i b h p; have := (u.right _ (by omega) (by omega)).mp p; omega)]
  omega

theorem Plate.ready (s : Size a c) (u : Plate a c l t P) (g : 0<l) :
    P (2*a) ∧ P (2*a-1) ∧ P (2*a-2) ∧ U a P (c-2)%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := u.lo
  refine ⟨(u.right _ (by omega) (by omega)).mpr (by omega),
    u.full _ (by unfold k; omega) (by omega),u.full _ (by unfold k; omega) (by omega),?_⟩
  unfold U
  rw [popfull (by intro i b h; rw [←Nat.add_sub_of_le b]; exact u.low _ (by omega))]
  omega

theorem Plate.parity (s : Size a c) (u : Plate a c l t P)
    (r : i<c-2) : T a P i + (if l<i then 1 else 0)=i := by
  have := s.width; have := s.offset; have := u.lo
  unfold T
  split
  · have v : pop P (2*a) (2*a+i)+1=2*a+i-2*a :=
      cutCount (x:=2*a+l) (by omega) (by omega)
        (by intro z b h; rw [u.right z b (by omega)]; omega)
    omega
  rw [popfull (by intro z b h; rw [u.right z b (by omega)]; omega)]
  omega

theorem Plate.toE (s : Size a c) (ext : ExtendedELaw a c) (u : Plate a c l t P)
    (p : P (a+i)) (q : P (a+j)) (r : i<a) (v : j<c-2) (ne : i≠j)
    (h : 0<b) (ev : b%2=0) (bl : b≤l) (bd : l≤c-4 ∨ b<l)
    (ends : (b=i ∧ b<j) ∨ (b=j ∧ b<i) ∨ (b=l ∧ l<i ∧ j=l+1))
    (mate : ∀ x, b≤x → x<c-2 → x%2=1 → x≠i → x≠j → x-1≠i ∧ x-1≠j)
    (d : l%2=1 → i<l) : ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := u.lt; have := u.lo
  let Q := duo a c P (a+i) (a+j)
  have cQ : ∀ z, 2*a≤z → (Q z ↔ z<2*a+b) := by
    intro z k'
    unfold Q; rw [duoEq]
    by_cases e : z<3*a
    · rw [u.right _ k' e]
      have := u.hi
      unfold D; omega
    refine iff_of_false (fun w => ?_) (by omega)
    have y := u.fourth _ (by omega) w.1
    have := d y.1; unfold D at w; omega
  have n : above a Q+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have e := u.even
  apply done (survives q (by omega) (by omega))
  refine ext (P:=Q) (duoFrame u.toFrame (by omega) (by omega)) ?_ h (by omega) ev
    (fun z w => (cQ _ (by omega)).mpr (by omega))
    (fun z => by have := (cQ _ (by omega)).mp z; omega) ?_ (by omega) ?_ ?_
  · intro z pz; by_cases a' : z<2*a
    · omega
    have := (cQ _ (by omega)).mp pz; omega
  · unfold T
    rw [Gap.add _ (j:=2*a+b) (by omega) (by omega),
      popfull (r:=2*a+b) (by intro z l r; exact (cQ _ l).mpr r),
      pop0 (l:=2*a+b) (by intro z l r p; have := (cQ _ (by omega)).mp p; omega)]
    omega
  · intro _
    obtain ⟨y,w,j'⟩ : ∃ y, (y=c-3 ∨ y=c-4) ∧ k a c+y≠i := by
      by_cases z : k a c+(c-3)=i
      · exact ⟨c-4,by omega⟩
      exact ⟨c-3,by omega⟩
    refine ⟨y,by omega,(duoSame ?_ ?_ ?_ ?_).mpr (u.full _ (by omega) (by unfold k; omega)),?_⟩
    all_goals first | (intro z pz; have := (cQ _ (by omega)).mp pz; omega) |
      (unfold k at *; omega)
  refine ⟨fun i => i-1,?_⟩
  dsimp only
  intro x b' v' px o
  unfold Q at px; rw [duoBefore (by omega) (by omega)] at px
  have := mate x b' v' o (by omega) (by omega)
  exact ⟨by omega,by omega,by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    (u.low _ (by omega)),by intros; omega⟩

#print axioms Plate.toE

end
end NearPass.LowC
