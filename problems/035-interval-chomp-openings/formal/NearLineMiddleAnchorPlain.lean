import NearLineMiddleAnchorMatch
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem meetC (s : Size a c) (hh : HallLaw a c) (f : Frame a c P)
    (u : ∀ t, P t → t<2*a+k a c) (b : above a P%2=0) (t : T a P a%2=0)
    (p : P a) (q : P (2*a)) (l : 2*a≤x) (d : P x) :
    won a c (cut a c P x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := u _ d
  obtain ⟨y,r,v,w,e,h⟩ : ∃ y, 2*a≤y ∧ y<3*a ∧ P y ∧ y≠x ∧ (x=2*a ∨ y=2*a) := by
    by_cases g : x=2*a
    · obtain ⟨y,r,v,w,e⟩ := popOther l (by omega) d t
      exact ⟨_,r,by omega,w,e,.inl g⟩
    exact ⟨_,by omega,by omega,q,by omega,.inr rfl⟩
  apply Hall.done (survives w e (by omega))
  have o : above a (duo a c P x y)=above a P :=
    Eq.trans (cPop (by omega) (by omega)) (cPop (by omega) (by omega))
  have i : T a (duo a c P x y) a + 2 = T a P a :=
    duoCount d w e.symm l (by omega) r (by omega) (by omega) c
  change Loss a c off (duo a c P x y)
  refine hh.near (duoFrame f (by omega) (by omega)) (fun z j => u z j.1.1)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr p) ?_ (by omega) (by omega)
  rw [duoBefore (by omega) (by omega)]
  rintro ⟨_,_,_⟩; omega

structure Plain (a c x r : Nat) (P : Board) extends Frame a c P where
  low : 2≤x
  top : x<c-2
  evenX : x%2=0
  le : r≤x
  evenR : r%2=0
  evenB : above a P%2=0
  gap : ¬P (a+x)
  aligned : pairs P a (a+x)
  row : ∀ t, 2*a≤t → (P t ↔ t<2*a+r)

structure Separate (a c x r : Nat) (P : Board) extends Plain a c x r P where
  last : ¬P (2*a-1)
  edge : ∃ g, x≤g ∧ g≤x+1 ∧ H a c P g%2=0
  safe : ∀ t, x<t → t≤c-2 → U a P t%2=1 → H a c P t%2=0

theorem Plain.max (s : Size a c) (h : Plain a c x r P) : ∀ i, P i → i<2*a+k a c := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.top; have := h.le
  intro i d
  by_cases l : 2*a≤i
  · have := (h.row _ l).mp d; omega
  omega

theorem Plain.meet (s : Size a c) (hh : HallLaw a c) (h : Plain a c x r P)
    (l : 2*a≤z) (d : P z) : won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.top; have := h.le; have := h.evenR; have := (h.row _ l).mp d
  have q : P (2*a) := (h.row _ (by omega)).mpr (by omega)
  apply meetC s hh h.toFrame (h.max s) h.evenB _ (Hall.forced (i:=0) s h.toFrame q
    (by omega) (by omega) (by omega) (by omega)) q l d
  unfold T
  rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
    popfull (by intro i j v; exact (h.row _ j).mpr v),
    pop0 (by intro i j _ p; have := (h.row _ (by omega)).mp p; omega)]
  omega

theorem Plain.odd (h : Plain a c x r P) (m : MinB a P b) (o : b%2=1) : x<b := by
  have := h.evenX
  by_cases v : b≤x
  · have d := h.aligned (a+(b-1)) (by omega) (by omega) (by omega)
    rw [show a+(b-1)+1=a+b by omega] at d
    exact False.elim (m.2 _ (by omega) (d.mpr m.1))
  omega

theorem Plain.atNext (h : Plain a c x r P) : U a P (x+1)%2=0 := by
  have := h.evenX
  unfold U
  rw [←Nat.add_assoc,pop,ite_eq_left (show a≤a+x by omega),bit0 h.gap,Nat.add_zero]
  exact h.aligned.even (by omega)

theorem Separate.free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (h : Separate a c x r P) : Hall.AFree a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply Hall.classify s ll hl h.toFrame
  · rintro t v ⟨u,w,⟨_,b,j,m,o⟩|⟨_,_,_,d⟩⟩
    · have := h.toPlain.odd m o; have := h.safe t (by omega) (by omega) u; omega
    exact h.last d
  intro t v ht
  obtain ⟨b,_,m,o,d,_⟩ := ht.minOdd
  obtain ⟨g,i,j,e⟩ := h.edge
  have := h.toPlain.odd m o
  have o' := ht.farOdd
  obtain ⟨z,w,l,q⟩ := popPoint (show pop P (a+k a c) (a+k a c+t)≠0 by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le w
  have := d n (by omega) q
  have ut := ht.test t (by omega)
  rw [pop0 (by intro z u v; omega)] at ut
  have := h.safe t (by omega) (by omega) (by omega)
  unfold H at *
  rw [Gap.add _ (j:=a+k a c+g) (by omega) (by omega),
    pop0 (l:=a+k a c) (by
      intro z a1 b1 c1
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le a1
      have := d n (by omega) c1; omega)] at o'
  rw [Gap.add _ (j:=a+k a c+t) (by omega) (by omega)] at e
  omega

end
end NearPass.Anchor
