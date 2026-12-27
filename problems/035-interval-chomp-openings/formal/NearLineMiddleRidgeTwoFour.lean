import NearLineMiddleRidgeTwoThree
import NearLineMiddlePassApexEdge
namespace NearPass.Index.Cliff
open Interval NearRim Band Hall Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1600000



theorem triExact (s : Size a c) (f : Frame a c P) (e : x=c-2 ∨ x=c-1)
    (b : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+(c-3) ∧ z≠a+x))
    (w : ∀ z,2*a≤z → (P z ↔ z<2*a+(c-3) ∧ z≠2*a+1)) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply Tri.win s
  refine ⟨f,fun z l h=>(b _ l (by omega)).mpr (by omega),?_,
    fun p=>((b _ (by omega) (by omega)).mp p).1 rfl,
    fun z l h=>(b _ (by omega) h).mpr (by omega),?_,
    (w _ (by omega)).mpr (by omega),fun g=>((w _ (by omega)).mp g).2 rfl,
    (w _ (by omega)).mpr (by omega),?_,?_⟩
  · intro z l h o;rw [b _ (by omega) (by omega),b _ (by omega) (by omega)];omega
  · have g : pop P a (a+x)+1=a+x-a :=cutCount (x:=a+(c-3)) (by omega) (by omega)
      (by intro z l u;rw [b _ l (by omega)];omega)
    have d : pop P (a+x) (2*a)+1=2*a-(a+x) :=cutCount (x:=a+x) (by omega) (by omega)
      (by intro z l u;rw [b _ (by omega) u];omega)
    unfold above;rw [Gap.add _ (j:=a+x) (by omega) (by omega)];omega
  · intro z l h o;rw [w _ (by omega),w _ (by omega)];omega
  intro z p
  by_cases h : z<2*a
  · omega
  exact ((w _ (by omega)).mp p).1

structure Four (a c : Nat) (P : Board) : Prop extends Frame a c P where
  row : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+(c-2))
  col : ∀ z,2*a≤z → (P z ↔ z<2*a+(c-3) ∧ z≠2*a+1 ∨ z=3*a-1)

theorem Four.ne (s : Size a c) (f : Four a c P) : above a P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have d:=cutCount (by omega) (by omega) f.row
  unfold above;omega

theorem Four.low (s : Size a c) (f : Four a c P) : U a P (c-2)%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold U;rw [popfull (fun z l h=>(f.row _ l (by omega)).mpr (by omega))];omega

theorem Four.pair (s : Size a c) (f : Four a c P) :
    Band.pair a c P (a+(c-3)) (3*a-1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have p := (f.row (a+(c-3)) (by omega) (by omega)).mpr (by omega)
  have q := (f.col (3*a-1) (by omega)).mpr (by omega)
  have g : Loss a c off (duo a c P (a+(c-3)) (3*a-1)) := by
    refine triExact s (duoFrame f.toFrame (by omega) (by omega)) (.inl rfl) ?_ ?_
    · intro z l u;rw [duoEq,f.row _ l u];unfold D;omega
    intro z l;rw [duoEq,f.col _ l];unfold D;omega
  refine ⟨⟨⟨q,by unfold D;omega⟩,g⟩,survives p (by omega) (by omega),?_⟩
  rw [swapped] at g;exact g

theorem Four.middle (s : Size a c) (f : Four a c P)
    (l : 2*a<x) (h : x<2*a+(c-3)) (p : P x)
    (u : a+(c-2)<y) (v : y<2*a-2) :
    Band.pair a c P x y := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q:=duo a c P x y
  have q:=(f.row y (by omega) (by omega)).mpr (by omega)
  have n : above a Q+1=above a P :=popDrop (by omega) (by omega) q (by
    intro z l u;unfold Q;rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega))
  have := f.ne s
  have eq (z) (d : 2*a≤z) : Q z ↔ z<2*a+(c-3) ∧ z≠2*a+1 ∧ z≠x := by
    unfold Q;rw [duoEq,f.col z d];unfold D;omega
  have e (z) (d : a≤z) (h : z<a+(c-2)) : Q z :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((f.row _ d (by omega)).mpr (by omega))
  refine both p q (by omega) (by omega) (by omega) ((Table.prot s).odd (r:=1) (P:=Q)
    (duoFrame f.toFrame (by omega) (by omega)) ?_ (by omega) (by omega) rfl
    (fun _ _=>(eq _ (by omega)).mpr (by omega)) (fun p=>by have :=(eq _ (by omega)).mp p;omega)
    ?_ (by omega) ?_ ?_ ?_ ?_)
  · intro z p;by_cases j : z<2*a
    · omega
    have :=(eq _ (by omega)).mp p;omega
  · have n : pop Q (2*a) (2*a+(c-3))+1=pop P (2*a) (2*a+(c-3)) :=
      popDrop (by omega) (by omega) p (by intro z l h;rw [eq _ l,f.col _ l];omega)
    have m : pop P (2*a) (2*a+(c-3))+1=2*a+(c-3)-2*a :=cutCount (x:=2*a+1)
      (by omega) (by omega) (by intro z l h;rw [f.col _ l];omega)
    unfold T;rw [Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
      pop0 (l:=2*a+(c-3)) (by intro z l h p;have := (eq _ (by omega)).mp p;omega)];omega
  · unfold U;rw [popfull e];omega
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((f.row _ (by omega) (by omega)).mpr (by omega))
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((f.row _ (by omega) (by omega)).mpr (by omega))
  intro i j _ _ g
  by_cases t : i=1
  · omega
  exact False.elim (g 1 (by omega) (by omega) (e _ (by omega) (by omega)))

#print axioms Four.middle
end
end NearPass.Index.Cliff
