import NearLineMiddleAnchorPenReturn
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Ret.bPair (s : Size a c) (f : Ret a c b w P)
    (p : P (a+i)) (v : i≤k a c) (u : 0<i) (d : T a P i%2=0) :
    Hall.Answer a c (Ret a c b w) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.odd; have := f.start; have := f.top
  obtain ⟨k',l,j,t,m,g⟩ := f.split _ u v d
  let Q := duo a c P (a+i) (a+(i-1))
  have q := Hall.forced (i:=i-1) s f.toFrame j (by omega) (by omega) (by omega) (by omega)
  have eb := f.eb; have o := f.low
  have n : above a Q +2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have e : F a c Q=F a c P := by
    apply fEq s
    intro y; unfold Right
    apply and_congr_right; intro h
    unfold Q; rw [duoEq]
    refine ⟨And.left,fun r => ⟨r,?_⟩⟩
    have := f.strict i u ⟨k',t⟩ y ⟨h,r⟩; unfold D; omega
  have left : ∀ z, 2*a≤z → z<2*a+k a c → (Q z ↔ P z ∧ z<2*a+(i-1)) := by
    intro z l u; unfold Q; rw [duoEq]; apply and_congr_right; intro _; unfold D; omega
  refine .inr ⟨_,survives q (by omega) (by omega),?_⟩
  change Ret a c b w Q
  refine ⟨duoFrame f.toFrame (by omega) (by omega),fun z p => f.roof z p.1.1,f.odd,f.start,
    f.top,by omega,fun p => f.last p.1.1,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.zero,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.origin,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.hold,
    ?_,?_,?_,?_,by rw [e]; exact f.even,fun y u p z q => f.strict _ u ⟨p.1,p.2.1.1⟩ _ ⟨q.1,q.2.1.1⟩⟩
  · rcases g with g|g
    · apply f.bp.drop (i:=a+(i-1)) (by omega) _ (by omega)
      intro z d v; unfold Q
      rw [duoBefore (by omega) (by omega)]
      exact and_congr_right (fun _ => by omega)
    exact f.bp.byEq (by omega) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))
  · by_cases y : i<w
    · have e : U a Q w+2=U a P w :=
        duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
      omega
    unfold U; rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
    exact o
  · unfold H; rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
    exact f.high
  intro x l' v' d'
  have u' : x<i-1 := by
    by_cases u : x<i-1
    · exact u
    unfold T at d d'
    rw [show 2*a+i=2*a+(i-1)+1 by omega,pop,ite_eq_left (show 2*a≤2*a+(i-1) by omega),bit1 j] at d
    rw [Gap.add _ (j:=2*a+(i-1)) (by omega) (by omega),
      pop0 (l:=2*a+(i-1)) (by intro z b r p; have := (left z (by omega) (by omega)).mp p; omega),
      popEq (Q:=P) (fun z b r => (left z b (by omega)).trans (and_iff_left r))] at d'
    omega
  unfold T at d'
  rw [popEq (Q:=P) (fun z b r => (left z b (by omega)).trans (and_iff_left (by omega)))] at d'
  obtain ⟨d,r,p,q,m,t⟩ := f.split x l' v' d'
  exact ⟨d,r,(left _ (by omega) (by omega)).mpr ⟨p,by omega⟩,
    (left _ (by omega) (by omega)).mpr ⟨q,by omega⟩,m,t⟩

theorem Ret.cMove (s : Size a c) (f : Ret a c b w P) (p : P z) (d : 2*a<z) :
    Hall.Answer a c (Ret a c b w) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.odd; have := f.start; have := f.top
  have := f.roof z p
  by_cases g : 2*a+k a c≤z
  · obtain ⟨i,j,⟨g,l,u,p,q,_⟩,m⟩ := arrange p g (by omega) f.even
    exact again p q (by omega) (by omega) (by omega) m (f.pairC s (by omega) l u p q (.inl g))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
  by_cases e : T a P i%2=0
  · obtain ⟨d,j,q,_⟩ := f.split _ (by omega) (by omega) e
    exact again q p (by omega) (by omega) (by omega) (.inr rfl)
      (f.pairC s (by omega) (by omega) (by omega) q p (.inr ⟨by omega,by omega,e⟩))
  have n : T a P (i+1)%2=0 := by
    unfold T at *; rw [←Nat.add_assoc,pop,ite_eq_left (show 2*a≤2*a+i by omega),bit1 p]; omega
  obtain ⟨d,j,_,q,_⟩ := f.split _ (by omega) (by omega) n
  exact again p q (by omega) (by omega) (by omega) (.inl rfl)
    (f.pairC s (by omega) (by omega) (by omega) p q (.inr ⟨by omega,by omega,n⟩))

theorem evenSep (s : Size a c) (tl : TwoRowsLaw a c) (f : Rows a c P)
    (n : above a P%2=0) (e : L a c P%2=0) (g : F a c P%2=0)
    (d : ∀ i, Left a c P i → ∀ j, Right a c P j → i<j) :
    Loss a c off P := by
  apply (tl f).mpr
  apply bothEven s n e g
  intro t l v o h
  have ne : ∃ i,Left a c P i ∧ t≤i := by
    apply Classical.byContradiction; intro no
    have := tAll (P:=P) v (fun i p => Nat.lt_of_not_ge (fun g => no ⟨_,p,g⟩))
    omega
  obtain ⟨i,p,w⟩ := ne
  have := vAll (P:=P) (t:=t) s (fun j q => Nat.le_trans w (Nat.le_of_lt (d i p j q)))
  omega

end
end NearPass.Anchor.Pen
