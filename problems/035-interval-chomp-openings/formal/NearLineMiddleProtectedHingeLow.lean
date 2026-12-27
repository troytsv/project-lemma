import NearLineMiddleProtectedHingeMove
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open LowC Guarded

theorem Panel.toE (s : Size a c) (ext : ExtendedELaw a c) (u : Panel a c l w t P)
    (p : P (a+i)) (q : P (a+j)) (r : i<a) (v : j<c-2) (ne : i≠j)
    (h : 0<b) (ev : b%2=0) (bl : b≤l) (bd : l≤c-4 ∨ b<l)
    (ends : (b=i ∧ b<j) ∨ (b=j ∧ b<i) ∨ (b=l ∧ l<i ∧ j=l+1))
    (mate : ∀ x, b≤x → x<c-2 → x%2=1 → x≠i → x≠j → x-1≠i ∧ x-1≠j)
    (d : i≤w) : ¬Loss a c off (cut a c P (a+i)) := by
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
    unfold D at w; omega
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

theorem Panel.hit (s : Size a c) (ll : LowLaw a c) (u : Panel a c l w t P)
    (g : 0<l) (r : i<c-2) (p : P (a+i)) (w : i=0 ∨ (i≤l ∧ i%2=1) ∨ (l<i ∧ i%2=0)) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width; have := s.offset
  obtain ⟨v,d,_,e⟩ := u.ready s g
  apply hitLow s ll u.toFrame e (by omega) (lastH s d) d r p (u.low _ (by omega)) v
  have h := u.parity s r; split at h <;> omega

theorem Panel.last (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (u : Panel a c l w t P) :
    ¬Loss a c off (cut a c P (2*a-1)) := by
  have := s.width;have := s.offset;have := s.even;have := u.lo;have := u.rem;have := u.lt;have := u.near
  have km : k a c=a+1-c := rfl
  have b : P a := u.start 0 (by omega)
  have q : P (2*a-1) := u.full _ (by omega) (by omega)
  let Q := duo a c P (2*a-1) a
  have d : above a Q+2=above a P := duoCount q b (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have := u.even
  have f : Frame a c Q := duoFrame u.toFrame (by omega) (by omega)
  have bound : ∀ z, Q z → z<2*a := by
    intro z p;have := u.zone s z p.1.1;unfold Q duo cut D at p;omega
  have lo (x : Nat) (r : x≤c-1) : U a Q x=x-1 := by
    by_cases j : x=0
    · subst x;unfold U;rw [pop0 (by intro z l r; omega)]
    have t : pop Q a (a+x)+1=a+x-a := by
      apply cutCount (x:=a) (by omega) (by omega)
      intro z b h;unfold Q;rw [duoBefore (by omega) (by omega)]
      refine ⟨by omega,fun k => ⟨?_,by omega⟩⟩
      rw [←Nat.add_sub_of_le b];exact u.start _ (by omega)
    unfold U;omega
  refine done (survives b (by omega) (by omega)) ((hh.pure f bound).mpr
    ⟨by omega,classify s ll hl f ?_ ?_⟩)
  · intro x r z
    have n := lo x (by omega)
    have t : H a c Q x+1=2*a-(a+k a c+x) := by
      apply cutCount (x:=2*a-1) (by omega) (by omega)
      intro z b h;unfold Q;rw [duoBefore (by omega) (by omega)]
      exact ⟨by omega,fun k => ⟨u.full _ (by omega) h,by omega⟩⟩
    have := z.1;have := z.2.1;omega
  intro _ _ t;have := t.lowOdd;have := lo (c-1) (by omega);omega

#print axioms Panel.last
#print axioms Panel.toE
end
end NearPass.Hinge
