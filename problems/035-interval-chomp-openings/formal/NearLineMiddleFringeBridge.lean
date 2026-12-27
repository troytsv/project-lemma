import NearLineMiddleFringeLedge
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


namespace Bridge
open Hinge

/-- Keep the panel on the left with only its distinguished D point moved
    one step to the right on the actual board. -/
structure BridgePair (a c l w t : Nat) (P Q : Board) : Prop where
  ref : Panel a c l w t P
  board : Frame a c Q
  lo : ¬Q (3*a+w)
  hi : Q (3*a+w+1)
  eq : ∀ z,z≠3*a+w → z≠3*a+w+1 → (Q z ↔ P z)

def Side (a c l w : Nat) (Q : Board) := ∃ t P,BridgePair a c l w t P Q

theorem BridgePair.swap (s : Size a c) (u : BridgePair a c l w t P Q) :
    cut a c Q (3*a+w+1)=cut a c P (3*a+w) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.ref.near;have :=u.ref.below;have :=u.ref.lt;have :=u.ref.span;have :=u.ref.lo
  funext z;apply propext
  by_cases d:z=3*a+w
  · subst z;exact iff_of_false (fun p=>u.lo p.1) (fun q=>q.2 (.inl rfl))
  by_cases b:z=3*a+w+1
  · subst z
    exact iff_of_false (fun p=>p.2 (.inl rfl))
      (by intro p;have :=u.ref.fourth _ (by omega) p.1;omega)
  unfold cut;rw [u.eq _ d b];apply and_congr_right;intro p
  have :=u.ref.zone s _ p;unfold D;omega

theorem BridgePair.still (u : BridgePair a c l w t P Q)
    (f : Panel a c l w v (duo a c P x y)) (b : a≤x) (d : a≤y)
    (h : ¬D a c x (3*a+w+1)) (g : ¬D a c y (3*a+w+1)) :
    Side a c l w (duo a c Q x y) := by
  refine ⟨v,_,f,duoFrame u.board b d,fun p=>u.lo p.1.1,⟨⟨u.hi,h⟩,g⟩,?_⟩
  intro z e n;rw [duoEq,duoEq,u.eq _ e n]

theorem BridgePair.gone (u : BridgePair a c l w t P Q)
    (h : D a c x (3*a+w)) (g : D a c x (3*a+w+1)) :
    cut a c Q x=cut a c P x := by
  funext z;apply propext
  by_cases d:z=3*a+w
  · subst z;exact iff_of_false (fun p=>p.2 h) (fun q=>q.2 h)
  by_cases b:z=3*a+w+1
  · subst z;exact iff_of_false (fun p=>p.2 g) (fun q=>q.2 g)
  unfold cut;rw [u.eq _ d b]

theorem BridgePair.eb (u : BridgePair a c l w t P Q) : above a Q%2=0 := by
  unfold above;rw [popEq (Q:=P) (fun _ _ _=>u.eq _ (by omega) (by omega))];exact u.ref.even

theorem BridgePair.atB (u : BridgePair a c l w t P Q) (e : z<2*a) : Q z ↔ P z :=
  u.eq _ (by omega) (by omega)

theorem BridgePair.atC (u : BridgePair a c l w t P Q) (b : 2*a≤z) (e : z<3*a) :
    Q z ↔ z<2*a+t ∧ z≠2*a+l := (u.eq _ (by omega) (by omega)).trans (u.ref.right _ b e)

theorem BridgePair.tip (s : Size a c) (sw : GuardedLaw a c) (u : BridgePair a c l w t P Q)
    (b : c-2≤i) (d : i<t) (o : i%2=0) : pair a c Q (a+i) (3*a+w+1) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.ref.near;have :=u.ref.below;have :=u.ref.lt;have :=u.ref.span;have :=u.ref.lo
  have p:=(u.atB (by omega)).mpr (u.ref.start _ d)
  have q : cut a c Q (a+i) (3*a+w+1):=⟨u.hi,by unfold D;omega⟩
  have h : cut a c Q (3*a+w+1) (a+i) :=survives p (by omega) (by omega)
  have g : Loss a c off (duo a c Q (3*a+w+1) (a+i)) := by
    unfold duo;rw [u.swap s]
    change Loss a c off (duo a c P (3*a+w) (a+i))
    rw [swapped]
    exact sw (u.ref.exchange s b d o) (u.ref.neutral s b d o)
  exact ⟨⟨q,by rw [swapped] at g;exact g⟩,h,g⟩

end Bridge

end
end NearPass.Index
