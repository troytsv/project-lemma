import NearLineEdgeHingeOne
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000


theorem One.middle (s : Size a c) (pl : ProtectedLaw a c) (h : One a c x e P)
    (j : a+(c-2)≤z) (v : z≤2*a-3) (p : P z) :
    won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.top;have :=h.low;have :=h.odd;have :=h.stock.stop;have :=h.stock.odd;have :=h.light.2.1
  obtain ⟨i,l,r,q,ne⟩ : ∃ i, a+2*(c-1)≤i ∧ i≤a+2*(c-1)+1 ∧ P i ∧ z≠i := by
    by_cases g : z=a+2*(c-1)
    · exact ⟨a+2*(c-1)+1,by omega,by omega,h.stock.high _ (by omega) (by omega),by omega⟩
    exact ⟨a+2*(c-1),by omega,by omega,h.stock.high _ (by omega) (by omega),g⟩
  have b : ∀ t,duo a c P z i t → t<2*a+(c-3) := by
    intro t d
    have := h.roof t d.1.1; have g := d.2; unfold D at g
    by_cases k' : t<2*a+(c-3)
    · exact k'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤t by omega)
    exact False.elim (h.gap s j (by omega) (by omega) d.1.1)
  have w : above a (duo a c P z i)+2=above a P :=
    duoCount p q ne (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := (h.counts s).2
  have same : ∀ t, 2*a≤t → t<2*a+(c-2) → (duo a c P z i t ↔ P t) :=
    fun t j r => duoSame (by omega) (by omega) (by omega) (by omega)
  apply Hall.done (survives q ne.symm (by omega))
  change Loss a c off (duo a c P z i)
  refine pl.odd (r:=x) (duoFrame h.toFrame (by omega) (by omega))
    (fun y p => by have := b _ p; omega) (by omega) (by omega) h.odd
    (fun j l=>(same _ (by omega) (by omega)).mpr ((h.lowC _ (by omega)).mpr l))
    (fun p=>by have := (h.lowC x (by omega)).mp p.1.1;omega) ?_ (by omega) ?_
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (h.stock.high _ (by omega) (by omega)))
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (h.stock.high _ (by omega) (by omega))) ?_
  · unfold T
    rw [Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
      pop0 (l:=2*a+(c-3)) (by intro y l _ p; have := b _ p; omega),
      popEq (Q:=P) (fun y l u => same _ l (by omega)),Nat.add_zero]
    exact h.small s
  · unfold U; rw [popEq (Q:=P) (fun y l u => duoSame (by omega) (by omega) (by omega) (by omega))]
    exact (h.counts s).1
  intro y t w q n
  by_cases g : y%2=1
  · exact g
  have d : y≤e := by
    by_cases b : y≤e
    · exact b
    exact False.elim (n _ h.top (by omega)
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.stock.edge))
  have o := h.shifted (a+(y-1)) (by omega) (by omega) (by omega)
  rw [show a+(y-1)+1=a+y by omega] at o
  exact False.elim (n _ (by omega) (by omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (o.mpr q.1.1)))
theorem One.pen (s : Size a c) (ll : LowLaw a c) (tl : TwoRowsLaw a c) (h : One a c x e P) :
    won a c (cut a c P (2*a-2)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.top;have :=h.low;have :=h.odd;have :=h.stock.stop;have :=h.stock.odd;have :=h.light.2.1
  by_cases b : P (a+(c-3))
  case neg =>
    let Q:=cut a c P (2*a-2)
    have n : above a Q+1=above a P := dPop (by omega) (by omega) (by omega) (h.stock.high _ (by omega) (by omega))
    have := (h.counts s).2
    have z : ∀ z,2*a+k a c≤z → z<3*a → ¬Q z := by
      intro z l w p
      obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le l
      have :=(h.highC _ (by omega) p.1).2 _ (by omega) b
      have :=p.2;unfold D at this;omega
    refine Pen.clearToEven s tl (h.toFrame.keep (by omega)) (survives (h.zero s) (by omega) (by omega))
      (survives (h.origin s) (by omega) (by omega)) ?_ (by change above a Q%2=0;omega) ?_
      (by unfold Hall.F;rw [pop0 z]) ?_
    · intro z p;have := h.roof z p.1;have :=p.2;unfold D at this;omega
    · unfold Hall.L;rw [cPop (by omega) (by omega),Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
        pop0 (l:=2*a+(c-3)) (by intro z l v w;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega);exact h.gap s i (by omega) (by omega) w),Nat.add_zero];exact h.small s
    intro _ _ _ _ q;exact False.elim (z _ (by omega) (by have :=q.1;omega) q.2)
  apply oneTest (t:=c-3) s ll (h.toFrame.keep (by omega))
    (survives (h.origin s) (by omega) (by omega)) (survives (h.stock.high _ (by omega) (by omega))
      (by omega) (by omega)) (by omega)
  · unfold U; rw [cPop (by omega) (by omega)]; apply minusOne b (by omega);rw [show a+(c-3)+1=a+(c-2) by omega];exact (h.counts s).1
  · unfold T; rw [cPop (by omega) (by omega)]; exact h.small s
  have e : H a c (cut a c P (2*a-2)) (c-3)+1=H a c P (c-3) :=
    dPop (by omega) (by omega) (by omega) (h.stock.high _ (by omega) (by omega))
  rw [h.stock.count s (by omega)] at e; omega

#print axioms One.pen
end
end NearPass.Hinge.Parcel
