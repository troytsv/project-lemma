import DuoPassStopBare
import CrestPassRise
namespace Screen.DuoPass.Stop
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

theorem Open.yTurn (s : Bounds a c k m) (h : Open a c k m P)
    (l : 4*a+k+3≤y) (u : y≤5*a) (p : P y) : Answer a c P y (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P y (3*a+1)
  let S:Board:=fun z=>R z ∧ z≤4*a
  let T:Board:=fun z=>R z ∧ 4*a+k+3≤z ∧ z≤5*a
  have q:=(h.q 1 (by omega)).mpr (by omega)
  have f : Room a c (3*a) R:=kept s.toSize h.f (by omega) (by omega)
  have g : Room a c (3*a) S := by
    refine ⟨⟨⟨fun x p=>f.ok.1 _ p.1,?_⟩,fun x l u=>⟨f.gen _ l u,by omega⟩⟩,
      fun x l u=>⟨f.haveAt _ l u,by omega⟩⟩
    rintro y ⟨p,t⟩ z w d e
    exact ⟨f.ok.2 y p z w d e,by omega⟩
  have a₀:=(h.q a (by omega)).mpr (by omega)
  rw [show 3*a+a=4*a by omega] at a₀
  have w : Y.Core a c m 2 S := by
    refine ⟨g,by omega,by omega,?_,⟨⟨⟨a₀,by unfold D;omega⟩,by unfold D;omega⟩,by omega⟩,
      fun _ p=>p.2⟩
    intro z u;unfold S R duo cut D;rw [h.q _ (by omega)];omega
  have eq : R=augment S T := by
    funext z;apply propext
    refine ⟨fun p=>?_,fun p=>p.elim And.left And.left⟩
    by_cases b:z≤4*a
    · exact .inl ⟨p,b⟩
    have :=h.t _ p.1.1;have :=p.2;unfold D at this
    exact .inr ⟨p,by omega,by omega⟩
  refine ⟨p,⟨q,by unfold D;omega⟩,?_⟩
  change Loss a c off R
  rw [eq]
  refine Y.risePlus (Q:=T) s w (fun _ p=>⟨p.2.1,by have :=p.2.2;omega⟩) ?_
  have d:=popDrop (Q:=T) l (by omega : y<5*a+1) p (by
    intro z b u;unfold T R duo cut D;simp only [and_assoc];apply and_congr_right;intro _;omega)
  rw [grow P (by omega),bit1 h.b] at d
  change pop T (4*a+k+3) (5*a+1)%2=0
  have :=h.e;omega

theorem Open.through (s : Bounds a c k m) (h : Open a c k m P)
    (l : 3*a+m<x) (u : x≤4*a) (p : P x)
    (e : pop (cut a c P x) (4*a+k+3) (5*a)%2=0) :
    Answer a c P x (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine ⟨p,⟨h.x,by unfold D;omega⟩,Y.single s (kept s.toSize h.f (by omega) (by omega))
    ?_ ?_ (by omega : 3≤x-3*a) (by omega) ?_⟩
  · intro z q;have :=h.t _ q.1.1;have :=q.1.2;have :=q.2;unfold D at *;omega
  · rw [popEq (Q:=cut a c P x) (by intro z l u;exact and_iff_left (by unfold D;omega))];exact e
  intro j l;unfold duo cut D;rw [h.q _ l];omega

theorem Open.below (s : Bounds a c k m) (h : Open a c k m P)
    (l : 3*a+m<x) (u : x≤4*a) (p : P x) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases e : pop (cut a c P x) (4*a+k+3) (5*a)%2=0
  · exact (h.through s l u p e).reject
  obtain ⟨y,b,v,q,d⟩ : ∃y, 4*a+k+3≤y ∧ y<5*a ∧ P y ∧ D a c x y := by
    apply Classical.byContradiction;intro z
    exact e (by
      rw [popEq (Q:=P) (by intro j l u;exact and_iff_left_of_imp (fun p d=>z ⟨_,l,u,p,d⟩))]
      exact h.e)
  let R:=duo a c P y (5*a)
  have low (z) (b : z≤4*a+1) : R z ↔ P z :=
    ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have full (j) (l : 3≤j) (u : j≤a) : R (3*a+j):=(low _ (by omega)).mpr ((h.q _ u).mpr (by omega))
  have a' : Loss a c off R := by
    refine Y.odd s (kept s.toSize h.f (by omega) (by omega))
      ((low _ (by omega)).mpr ((h.q 0 (by omega)).mpr (by omega))) ((low _ (by omega)).mpr ((h.q _ (by omega)).mpr (by omega)))
      (fun q=>(h.q 2 (by omega)).mp q.1.1 rfl) ?_ ((low _ (by omega)).mpr h.x)
      ⟨?_,?_,fun z l u=>full _ (by omega) (by omega)⟩ ?_
    · intro z p;have :=h.t _ p.1.1;have :=p.2;unfold D at this;omega
    · intro z l u _;rw [Nat.add_assoc]
      exact iff_of_true (full _ l (by omega)) (full _ (by omega) (by omega))
    · intro z l u _;simp only [Nat.add_assoc]
      exact iff_of_true (full _ (by omega) (by omega)) (full _ (by omega) (by omega))
    have m:=popDrop (Q:=R) b v q (by
      intro z l u;unfold R duo cut D;simp only [and_assoc];apply and_congr_right;intro _;omega)
    have :=h.e;omega
  have f : cut a c R x=cut a c P x := by
    funext z;apply propext
    refine ⟨fun t=>⟨t.1.1.1,t.2⟩,fun r=>⟨⟨⟨r.1,?_⟩,?_⟩,r.2⟩⟩
    · have :=h.t _ r.1;have :=r.2;unfold D at *;omega
    have :=h.t _ r.1;have :=r.2;unfold D at *;omega
  exact fun g=>(recursion.mp a').2 ⟨x,(low _ (by omega)).mpr p,by rw [f];exact g.2⟩
#print axioms Open.below
end
end Screen.DuoPass.Stop
