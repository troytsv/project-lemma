import NearLineMiddleRidgeTwoExtended
import NearLineMiddleCanopyOneEven
import NearLineMiddleRidgeOneFront
import NearLineMiddlePassDry
namespace NearPass.Index.Cliff
open Interval NearRim Band Hall Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1600000


open Hinge
structure Flat (a c : Nat) (P : Board) : Prop extends Single.Head a c P where
  even : pop P (2*a+(c-2)) (3*a-2)%2=0
  hole : ¬P (3*a-4)
  roof : ∀ z,P z → z<3*a-2

theorem Flat.small (s : Size a c) (u : Flat a c P) (b : i<c-2)
    (d : i=0 ∨ i=1 ∨ i%2=0) : ¬goodAt a c off P (a+i) := by
  have := s.width;have := s.offset;have := s.even
  have ke : k a c=a+1-c := rfl
  have n : U a P (c-2)%2=0 := by unfold U;rw [popfull (fun _ h v=>u.row _ h (by omega))];omega
  have last :=u.row (2*a-1) (by omega) (by omega)
  intro p
  refine LowC.hitLow s (lowLaw s) u.toFrame n (by omega) (Guarded.lastH s last) last b p.1
    (u.row _ (by omega) (by omega)) ((u.left _ (by omega) (by omega)).mpr (by omega)) ?_ p.2
  by_cases j : i≤1
  · unfold T;rw [popfull (by intro z h v;exact (u.left _ h (by omega)).mpr (by omega))];omega
  have n : T a P i+1=2*a+i-2*a :=
    cutCount (x:=2*a+1) (by omega) (by omega) (fun _ h v=>u.left _ h (by omega))
  omega

theorem Flat.highB (s : Size a c) (u : Flat a c P) (b : a+(c-2)≤x) (h : x<2*a-2) :
    ¬goodAt a c off P x := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  let y := if x=a+(c-2) then a+k a c else a+(c-2)
  have d : x=a+(c-2) ∧ y=a+k a c ∨ x>a+(c-2) ∧ y=a+(c-2) := by unfold y;split <;> omega
  let Q := duo a c P x y
  intro p
  have q := u.row y (by omega) (by omega)
  have n : above a Q+2=above a P := duoCount p.1 q (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have t : above a P=a := by unfold above;rw [popfull u.row];omega
  have eq (z : Nat) (l : 2*a≤z) : Q z ↔ z<2*a+(c-2) ∧ z≠2*a+1 := by
    unfold Q;rw [duoEq]
    by_cases f : z<2*a+(c-2)
    · rw [u.left _ l f];unfold D;omega
    exact iff_of_false (fun q=>by
      by_cases j : z<3*a
      · unfold D at q;omega
      have := u.high z q.1 (by omega);unfold D at q;omega) (by omega)
  have low (z : Nat) (l : a≤z) (v : z<a+(c-2)) : Q z :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row _ l (by omega))
  refine done (survives q (by omega) (by omega)) (plainLaw s (lowLaw s) (Table.highRule s)
    (P:=Q) (r:=1) ⟨duoFrame u.toFrame (by omega) (by omega),by omega,rfl,by omega,
      fun _ _=>low _ (by omega) (by omega),?_,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row _ (by omega) (by omega)),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row _ (by omega) (by omega)),
      by omega,fun _ _=>(eq _ (by omega)).mpr (by omega),
      fun q=>by have := (eq _ (by omega)).mp q;omega,?_,?_⟩) p.2
  · intro z l r m;exact iff_of_true (low _ (by omega) (by omega)) (low _ (by omega) (by omega))
  · intro z l r m;rw [eq _ (by omega),eq _ (by omega)];omega
  intro z q;by_cases j : z<2*a
  · omega
  have := (eq _ (by omega)).mp q;omega


theorem Flat.finalB (s : Size a c) (u : Flat a c P) : pair a c P (2*a-2) (2*a-1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q:=duo a c P (2*a-2) (2*a-1)
  have eq (z) (l : 2*a≤z) : Q z ↔ P z := by
    unfold Q;rw [duoEq];apply and_iff_left_of_imp;intro p
    have :=u.roof z p;unfold D;omega
  have c0 (z) (l : 2*a≤z) (h : z<2*a+(c-2)) : Q z ↔ z≠2*a+1 := (eq _ l).trans (u.left _ l h)
  refine both (u.row _ (by omega) (by omega)) (u.row _ (by omega) (by omega))
    (by omega) (by omega) (by omega) (Turn.win s (t:=c-4) (P:=Q)
      ⟨⟨duoFrame u.toFrame (by omega) (by omega),by omega,by omega,by omega,rfl,by omega,by omega,?_,
        fun z p=>by have :=u.roof _ p.1.1;omega,(c0 _ (by omega) (by omega)).mpr (by omega),
        fun p=>((c0 _ (by omega) (by omega)).mp p) rfl,by intro z l h;omega,?_⟩,by omega,?_,?_,?_⟩)
  · intro z l h;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ l h)];omega
  · intro z l h o;rw [c0 _ (by omega) (by omega),c0 _ (by omega) (by omega)];omega
  · rw [c0 _ (by omega) (by omega),c0 _ (by omega) (by omega)];omega
  · rw [show 2*a+k a c+(c-4)-1=3*a-4 by omega];exact fun p=>u.hole p.1.1
  rw [show 2*a+k a c+(c-4)+1=3*a-2 by omega,Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
    popfull (fun _ l h=>(c0 _ (by omega) h).mpr (by omega)),popEq (Q:=P) (fun _ _ _=>eq _ (by omega))]
  have :=u.even;omega

#print axioms Flat.highB
#print axioms Flat.finalB
end
end NearPass.Index.Cliff
