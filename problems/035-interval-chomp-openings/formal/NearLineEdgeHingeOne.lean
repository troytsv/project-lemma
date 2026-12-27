import NearLineEdgeHingeSecond
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000



theorem lowAttack (s : Size a c) (ll : LowLaw a c)
    (f : Frame a c P) (v : Stock a c e P) (q : P (2*a))
    (b : U a P (c-2)%2=0) (l : a<z) (u : z<a+(c-2)) (p : P z)
    (e : pop P (2*a) (z+a)%2=1) : won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have n : U a (cut a c P z) (c-2)+1=U a P (c-2) := dPop (by omega) (by omega) u p
  apply oneTest (t:=c-2) s ll (f.keep (by omega))
    (survives q (by omega) (by omega)) (survives (v.high _ (by omega) (by omega))
      (by omega) (by omega)) (by omega) (by omega)
  · unfold T
    rw [Gap.add _ (j:=z+a) (by omega) (by omega),
      pop0 (l:=z+a) (by intro i j r t; have := t.2; unfold D at this; omega)]
    rw [popEq (Q:=P) (fun i j r => ⟨fun g => g.1,fun g => survives g (by omega) (by omega)⟩)]
    omega
  have d : H a c (cut a c P z) (c-2)=H a c P (c-2) := cPop (by omega) (by omega)
  rw [d,v.count s (by omega)]
  omega

theorem One.zero (_s : Size a c) (h : One a c x e P) : P a :=
  h.prefixB 0 h.low

theorem One.origin (s : Size a c) (h : One a c x e P) : P (2*a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  exact (h.lowC 0 (by omega)).mpr h.low

theorem One.cp (s : Size a c) (h : One a c x e P) : pairs P (2*a+1) (2*a+(c-3)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=h.odd
  intro i l v o
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤i by omega)
  rw [Nat.add_assoc,h.lowC _ (by omega),h.lowC _ (by omega)]; omega

theorem One.gap (_s : Size a c) (h : One a c x e P) (i) (v : c-3≤i) (l : i<k a c) : ¬P (2*a+i) := by
  have :=h.top;have :=h.stock.stop
  intro p;have := (h.lowC _ l).mp p;omega

theorem One.strict (s : Size a c) (h : One a c x e P) (i j) (l : i<c-3) (p : P (2*a+i))
    (v : j<c-1) (q : P (2*a+k a c+j)) : i<j := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=(h.lowC _ (by omega)).mp p;have :=(h.highC _ v q).1;omega

theorem One.small (s : Size a c) (h : One a c x e P) : T a P (c-3)%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.top;have :=h.low;have :=h.odd;have :=h.stock.stop;have :=h.stock.odd;have :=h.light.2.1
  exact oddFrom (h.origin s) (by omega) (h.cp s) (by omega)

theorem One.zeroMove (s : Size a c) (ll : LowLaw a c) (h : One a c x e P) :
    won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.top;have :=h.low;have :=h.odd;have :=h.stock.stop;have :=h.stock.odd;have :=h.light.2.1
  obtain ⟨b,j,m,o⟩ := shiftMin s (by omega) (by omega) (by omega)
    (h.bp s) (h.stock.edge)
  apply oddZero (t:=b+1) s ll h.toFrame (h.zero s) (by omega) (by omega) _ _ ⟨_,by omega,m,o⟩
  · unfold U
    rw [firstBit (h.zero s) (by omega),Gap.add _ (j:=a+b) (by omega) (by omega)]
    rw [pop0 (l:=a+1) (r:=a+b) (by
      intro z l v p
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
      exact m.2 i (by omega) (survives p (by omega) (by omega))),
      popfull (l:=a+b) (by intro z l v; rw [show z=a+b by omega]; exact m.1.1)]
    omega
  rw [h.stock.count s (by omega)]
  omega
theorem One.last (s : Size a c) (ol : OriginLaw a c) (h : One a c x e P) :
    won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.top;have :=h.low;have :=h.odd;have :=h.stock.stop;have :=h.stock.odd;have :=h.light.2.1
  obtain ⟨z,l,u,p,d⟩ := Gap.popmax (show pop P (2*a) (2*a+(c-3))≠0 from
    fun e => popVoid e (by omega) (by omega) (h.origin s))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have n : above a (cut a c P (2*a-1))+1=above a P :=
    dPop (by omega) (by omega) (by omega) (h.stock.high _ (by omega) (by omega))
  have := (h.counts s).2
  have max : ∀ z,cut a c P (2*a-1) z → z<3*a := by
    intro z q; have := h.roof z q.1; have := q.2; unfold D at this; omega
  apply ol.exit (m:=i+1) (h.toFrame.keep (by omega))
    (survives (h.zero s) (by omega) (by omega)) _ (fun q => q.2 (.inl rfl))
    (survives (h.origin s) (by omega) (by omega)) (by omega) (by omega) max
  · intro z q g
    have := max _ q
    by_cases b : z<2*a+(i+1)
    · exact .inl b
    by_cases v : z<2*a+(c-3)
    · exact False.elim (d _ (by omega) v q.1)
    by_cases e : z<2*a+k a c
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
      exact False.elim (h.gap s j (by omega) (by omega) q.1)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+k a c≤z by omega)
    have := h.strict s i j (by omega) p (by omega) q.1
    exact .inr (by omega)
  · refine ⟨fun j => j-1,?_⟩
    intro j b v q e
    dsimp only
    have o := (h.cp s) (2*a+(j-1)) (by omega) (by omega) (by omega)
    rw [show 2*a+(j-1)+1=2*a+j by omega] at o
    exact ⟨by omega,by omega,survives (o.mpr q.1) (by omega) (by omega),by intros; omega⟩
  · have j := (h.cp s).even (by omega)
    rw [Gap.add _ (j:=2*a+(i+1)) (by omega) (by omega),
      pop0 (l:=2*a+(i+1)) d] at j
    rw [cPop (by omega) (by omega)]; omega
  intro q
  exact survives (((h.bp s) _ (by omega) (by omega) rfl).mp q.1) (by omega) (by omega)

theorem One.cZero (s : Size a c) (hh : HallLaw a c) (h : One a c x e P) :
    won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.top;have :=h.low;have :=h.odd;have :=h.stock.stop;have :=h.stock.odd;have :=h.light.2.1
  have q := h.stock.high (a+2*(c-1)) (by omega) (by omega)
  have n : above a (duo a c P (2*a) (a+2*(c-1)))+1=above a P :=
    popDrop (by omega) (by omega) q (fun z l v => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have := (h.counts s).2
  have b : ∀ z, duo a c P (2*a) (a+2*(c-1)) z → z<2*a+(c-3) := by
    intro z p; have := h.roof z p.1.1
    have g := p.2; have w := p.1.2; unfold D at g w
    by_cases hj : z<2*a+(c-3)
    · exact hj
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    exact False.elim (h.gap s j (by omega) (by omega) p.1.1)
  apply Hall.done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P (2*a) (a+2*(c-1)))
  refine hh.near (duoFrame h.toFrame (by omega) (by omega))
    (fun z p => by have := b _ p; omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (h.zero s))
    (fun d => d.1.2 (.inl rfl)) (by omega) ?_
  unfold T
  rw [Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
    pop0 (l:=2*a+(c-3)) (by intro z l _ p; have := b _ p; omega)]
  have o : pop (duo a c P (2*a) (a+2*(c-1))) (2*a) (2*a+(c-3))+1=
      pop P (2*a) (2*a+(c-3)) := popDrop (by omega) (by omega) (h.origin s) (fun z l v => by
        rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have g := h.small s; unfold T at g; omega

#print axioms One.last
end
end NearPass.Hinge.Parcel
