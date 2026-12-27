import NearLineMiddleProtectedHingePrevClose
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Guarded

structure Last (a c t : Nat) (P : Board) extends Dusk a c (c-3) t P where
  last : ¬P (2*a-1)
  edge : pairs P (a+k a c) (2*a-1)

theorem Last.dual (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Last a c t P) (e : i%2=0) (d : i<c-2) :
    Loss a c off (duo a c P (a+i) (a+i+1)) := by
  have := s.width;have := s.offset;have := s.even;have := u.start;have := u.top
  let Q := duo a c P (a+i) (a+i+1)
  have q : P (a+i+1) := by rw [Nat.add_assoc];exact u.row _ (by omega)
  have n : above a Q+2=above a P := duoCount (u.row _ d) q (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := u.even
  have m : EvenMate a c i Q := by
    refine ⟨fun i=>i-1,?_⟩;dsimp
    intro x h v p o;have := p.2;unfold D at this
    exact ⟨by omega,by omega,by omega,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row _ (by omega)),
      by intros;omega⟩
  have right : ∀ z,2*a≤z → (Q z ↔ z<2*a+i) := by
    intro z h;unfold Q;rw [duoEq,u.right _ h];unfold D;omega
  have f : Frame a c Q := duoFrame u.toFrame (by omega) (by omega)
  have hh:=hallLaw s ll hl
  by_cases h : i=0
  · subst i
    have b : ∀ z,Q z → z<2*a := by
      intro z p;by_cases d : z<2*a
      · exact d
      have := (right _ (by omega)).mp p;omega
    exact (hh.pure f b).mpr ⟨by omega,noOdd s ll hl f b m⟩
  refine (protectedLaw s ll hl hh).even (P:=Q) f ?_ (by omega) (by omega) e
    (fun x v=>(right _ (by omega)).mpr (by omega)) (fun p=>by have := (right _ (by omega)).mp p;omega)
    ?_ (by omega) (fun x=>False.elim (u.last x.1.1)) m
  · intro z p;by_cases d : z<2*a
    · omega
    have := (right _ (by omega)).mp p;omega
  unfold T;rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),
    popfull (r:=2*a+i) (by intro z h v;exact (right _ h).mpr v),
    pop0 (by intro z h v p;have := (right _ (by omega)).mp p;omega)];omega

theorem Last.center (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Last a c t P) (p : P x) (b : a+(c-2)≤x) (h : x<a+k a c) :
    ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P x a
  have z : P a := u.row 0 (by omega)
  have n : above a Q+2=above a P := duoCount p z (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have := u.even
  have g : Frame a c Q := duoFrame u.toFrame (by omega) (by omega)
  have ub : ∀ z,Q z → z<2*a := by
    intro z p;by_cases h : z<2*a
    · exact h
    have := u.aboveC s (by omega) p.1.1;have := p.2;unfold D at this;omega
  have lo (i : Nat) (v : i<c-1) : U a Q i=i-1 := by
    by_cases j : i=0
    · subst i;unfold U;rw [pop0 (by intro z l r; omega)]
    have m : U a Q i+1=a+i-a := by
      apply cutCount (x:=a) (by omega) (by omega)
      intro z l r;unfold Q;rw [duoBefore (by omega) (by omega)]
      refine ⟨by omega,fun k => ⟨?_,by omega⟩⟩
      rw [←Nat.add_sub_of_le l];exact u.row _ (by omega)
    omega
  have pair : pairs Q (a+k a c) (2*a-1) := u.edge.byEq (by omega)
    (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
  refine done (survives z (by omega) (by omega)) (((hallLaw s ll hl).pure g ub).mpr
    ⟨by omega,classify s ll hl g ?_ ?_⟩)
  · rintro i j ⟨q,r,_⟩
    have := lo i j
    have e := (pair.sub (i:=a+k a c+i) (by omega) (Nat.le_refl _) (by omega)).even (by omega)
    unfold H at r
    rw [Gap.add _ (j:=2*a-1) (by omega) (by omega),
        pop0 (l:=2*a-1) (by intro z d v p;exact u.last ((by omega : z=2*a-1) ▸ p.1.1))] at r
    omega
  intro i j h
  have y := h.farOdd
  have d := pair.even (by omega)
  have := lo (c-3) (by omega)
  rcases h.test (c-3) (by omega) with e|e
  · omega
  have r : i<c-2 := by
    by_cases g : i=c-2
    · rw [show a+k a c+i=2*a-1 by omega] at y;omega
    omega
  rw [pop0 (by intro d i j;omega)] at e
  omega

#print axioms Last.dual
#print axioms Last.center
end
end NearPass.Hinge
