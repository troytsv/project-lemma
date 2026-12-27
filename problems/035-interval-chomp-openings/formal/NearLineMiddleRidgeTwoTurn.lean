import NearLineMiddleRidgeTwoMoved
namespace NearPass.Index.Cliff
open Interval NearRim Band Hall Anchor Anchor.Pen Two
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1600000


structure Turn (a c t : Nat) (P : Board) : Prop extends Trail a c 1 t P where
  long : 6≤t
  early : P (2*a+t) ↔ P (2*a+t+1)
  gone : ¬P (2*a+k a c+t-1)
  tail : pop P (2*a+t) (2*a+k a c+t+1)%2=0

theorem Turn.shift (s : Size a c) (f : Turn a c t P) (tip : P (2*a+k a c+t))
    (step : ∀ x, 0<x → x<t → x%2=0 → WSpan a c t P x%2=1) :
    Loss a c off (duo a c P (a+(k a c+t)) (a+(k a c+(t-2)))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.long;have :=f.high;have :=f.even
  let Q:=duo a c P (a+(k a c+t)) (a+(k a c+(t-2)))
  let R:Board:=fun z=>P z ∧ z≤a+k a c+(t-2) ∨ P z ∧ 2*a≤z ∧ z<2*a+k a c+(t-2)
  have rb (z) (l : a≤z) (v : z<2*a) : R z ↔ z≤a+k a c+(t-2) := by
    unfold R;rw [f.row _ l v];omega
  have rc (z) (l : 2*a≤z) : R z ↔ P z ∧ z<2*a+k a c+(t-2) := by
    unfold R;rw [and_iff_right l,or_iff_right (by intro p;have :=p.2;omega)]
  have sub (z) (p:R z) : P z:=p.elim And.left And.left
  have bound (z) (p:R z) : z<2*a+k a c+(t-2) := by unfold R at p;omega
  have fr : Frame a c R := by
    refine ⟨⟨fun _ p=>f.field.1 _ (sub _ p),by intro z h;omega,?_⟩,fun _ l q=>.inl ⟨f.base _ l q,by omega⟩⟩
    intro z p x b d
    have :=bound _ p
    have q:=f.field.2.2 z (sub _ p) x b d
    by_cases e : z=x
    · subst z;exact p
    by_cases v : 2*a≤x
    · exact (rc _ v).mpr ⟨q,by unfold D at d;omega⟩
    exact .inl ⟨q,by unfold D at d;omega⟩
  have old (z) (l : 2*a≤z) (u : z<2*a+k a c+(t-2)) : R z ↔ P z :=
    (rc _ l).trans (and_iff_left u)
  have seed : Trail a c 1 (t-2) R := by
    refine ⟨fr,by omega,by omega,by omega,rfl,by omega,by omega,rb,
      fun z p=>by have :=bound _ p;omega,(old _ (by omega) (by omega)).mpr f.origin,
      fun p=>f.gap (sub _ p),by intro z l u;omega,?_⟩
    exact (f.post.sub (by omega) (by omega) (by omega)).byEq (by omega) (fun _ _ _=>old _ (by omega) (by omega))
  have guard : R (2*a+k a c+1) → R (2*a+k a c+(t-2)-1) → R (2*a+k a c+(t-2)-2) := by
    intro _ q
    apply (old _ (by omega) (by omega)).mpr
    have j :=sub _ q
    have e :=step (t-4) (by omega) (by omega) (by omega)
    have d :=step (t-2) (by omega) (by omega) (by omega)
    let z:=2*a+k a c+(t-4)
    rw [show 2*a+k a c+(t-2)-1=z+1 by unfold z;omega] at j
    rw [show 2*a+k a c+(t-2)-2=z by unfold z;omega]
    have n : pop P z (z+2)%2=0 := by
      unfold WSpan at e d;rw [Gap.add _ (j:=2*a+k a c+(t-2)) (by omega) (by omega)] at e
      rw [show z+2=2*a+k a c+(t-2) by unfold z;omega]; unfold z;omega
    apply Classical.byContradiction;intro h
    rw [popSingle (by omega) (by omega) j (by intro w l r p;by_cases t : w=z;exact False.elim (h (t ▸ p));omega)] at n
    omega
  have reg : Regular a c 1 (t-2) R := by
    refine ⟨seed,fun p=>by have :=bound _ p;omega,?_,guard,by intro e;omega⟩
    have n:=f.tail
    rw [pop,ite_eq_left (show 2*a+t≤2*a+k a c+t by omega),bit1 tip] at n
    have d:=step (t-2) (by omega) (by omega) (by omega)
    unfold WSpan at d
    rw [Gap.add _ (j:=2*a+k a c+(t-2)) (by omega) (by omega)] at n
    have e := (f.post.sub (i:=2*a+(t-2)) (by omega) (Nat.le_refl _) (by omega)).even (by omega)
    rw [popEq (Q:=P) (fun _ _ h=>old _ (by omega) h),
      Gap.add _ (j:=2*a+t) (by omega) (by omega)]
    omega
  refine Slide.win s (R:=R) (t:=t-2) ⟨duoFrame f.toFrame (by omega) (by omega),reg,?_,?_⟩
  · intro z l u;rw [duoBefore (by omega) (by omega),f.row _ l u];omega
  intro z l;rw [duoEq,rc _ l];apply and_congr_right;intro p
  have :=f.bound _ p;unfold D;omega

#print axioms Turn.shift
end
end NearPass.Index.Cliff
