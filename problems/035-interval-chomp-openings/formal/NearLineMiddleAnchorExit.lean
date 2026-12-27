import NearLineMiddleAnchorWing
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Wing.last (s : Size a c) (ol : OriginLaw a c) (h : Wing a c P) :
    won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨z,l,u,p,d⟩ := Gap.popmax (show pop P (2*a) (2*a+(c-3))≠0 from
    fun e => popVoid e (by omega) (by omega) h.origin)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have n : above a (cut a c P (2*a-1))+1=above a P :=
    dPop (by omega) (by omega) (by omega) (fullAt h.high (by omega) (by omega))
  have := h.total s
  have max : ∀ z,cut a c P (2*a-1) z → z<3*a := by
    intro z q; have := h.roof z q.1; have := q.2; unfold D at this; omega
  apply ol.exit (m:=i+1) (h.toFrame.keep (by omega))
    (survives h.zero (by omega) (by omega)) _ (fun q => q.2 (.inl rfl))
    (survives h.origin (by omega) (by omega)) (by omega) (by omega) max
  · intro z q g
    have := max _ q
    by_cases b : z<2*a+(i+1)
    · exact .inl b
    by_cases v : z<2*a+(c-3)
    · exact False.elim (d _ (by omega) v q.1)
    by_cases e : z<2*a+k a c
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
      exact False.elim (h.gap j (by omega) (by omega) q.1)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+k a c≤z by omega)
    have := h.strict i j (by omega) p (by omega) q.1
    exact .inr (by omega)
  · refine ⟨fun j => j-1,?_⟩
    intro j b v q e
    dsimp only
    have o := h.cp (2*a+(j-1)) (by omega) (by omega) (by omega)
    rw [show 2*a+(j-1)+1=2*a+j by omega] at o
    exact ⟨by omega,by omega,survives (o.mpr q.1) (by omega) (by omega),by intros; omega⟩
  · have j := h.cp.even (by omega)
    rw [Gap.add _ (j:=2*a+(i+1)) (by omega) (by omega),
      pop0 (l:=2*a+(i+1)) d] at j
    rw [cPop (by omega) (by omega)]; omega
  intro q
  exact survives ((h.bp _ (by omega) (by omega) rfl).mp q.1) (by omega) (by omega)

theorem Wing.cZero (s : Size a c) (hh : HallLaw a c) (h : Wing a c P) :
    won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have q := h.high (c-1) (by omega) (by omega)
  have n : above a (duo a c P (2*a) (a+(c-1)))+1=above a P :=
    popDrop (by omega) (by omega) q (fun z l v => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have := h.total s
  have b : ∀ z, duo a c P (2*a) (a+(c-1)) z → z<2*a+(c-3) := by
    intro z p; have := h.roof z p.1.1
    have g := p.2; have w := p.1.2; unfold D at g w
    by_cases hj : z<2*a+(c-3)
    · exact hj
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    exact False.elim (h.gap j (by omega) (by omega) p.1.1)
  apply Hall.done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P (2*a) (a+(c-1)))
  refine hh.near (duoFrame h.toFrame (by omega) (by omega))
    (fun z p => by have := b _ p; omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.zero)
    (fun d => d.1.2 (.inl rfl)) (by omega) ?_
  unfold T
  rw [Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
    pop0 (l:=2*a+(c-3)) (by intro z l _ p; have := b _ p; omega)]
  have o : pop (duo a c P (2*a) (a+(c-1))) (2*a) (2*a+(c-3))+1=
      pop P (2*a) (2*a+(c-3)) := popDrop (by omega) (by omega) h.origin (fun z l v => by
        rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have g := h.small s; unfold T at g; omega

theorem wReturn (pl : ProtectedLaw a c) (f : Frame a c P)
    (b : ∀ z, P z → z<2*a+(c-2)) (q : P (2*a)) (d : ¬P (2*a+(c-3)))
    (n : T a P a%2=1) (m : above a P%2=1) (u : U a P (c-2)%2=0)
    (l : P (2*a-1)) (p : P (2*a-2)) (w : pairs P (a+1) (a+(c-3)))
    (v : ∀ i, 0<i → i<c-3 → i%2=0 → P (2*a+(i-1)) → P (2*a+i))
    (s : Size a c) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨i,j,z,g,t⟩ := popMin (P:=fun y => ¬P (2*a+y))
    (show pop (fun y => ¬P (2*a+y)) 0 (c-2)≠0 from fun e => popVoid e (by omega) (by omega) d)
  have pos : 0<i := Nat.pos_of_ne_zero (fun e => g (by rw [e]; exact q))
  have full : ∀ y, y<i → P (2*a+y) :=
    fun y b => Classical.byContradiction (t y (by omega) b)
  have o : i%2=1 := by
    by_cases e : i%2=1
    · exact e
    exact False.elim (g (v i pos (by omega) (by omega) (full _ (by omega))))
  apply pl.odd f b pos (by omega) o full g n m u l p
  intro y a' b' w' no
  by_cases e : y%2=1
  · exact e
  have z' := w (a+(y-1)) (by omega) (by omega) (by omega)
  rw [show a+(y-1)+1=a+y by omega] at z'
  exact False.elim (no (y-1) (by omega) (by omega) (z'.mpr w'))

theorem Wing.middle (s : Size a c) (pl : ProtectedLaw a c) (h : Wing a c P)
    (j : a+(c-2)≤z) (v : z≤2*a-3) (p : P z) :
    won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨i,l,r,q,ne⟩ : ∃ i, a+2*(c-1)≤i ∧ i≤a+2*(c-1)+1 ∧ P i ∧ z≠i := by
    by_cases g : z=a+2*(c-1)
    · exact ⟨a+2*(c-1)+1,by omega,by omega,fullAt h.high (by omega) (by omega),by omega⟩
    exact ⟨a+2*(c-1),by omega,by omega,fullAt h.high (by omega) (by omega),g⟩
  have b : ∀ t,duo a c P z i t → t<2*a+(c-3) := by
    intro t d
    have := h.roof t d.1.1; have g := d.2; unfold D at g
    by_cases k' : t<2*a+(c-3)
    · exact k'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤t by omega)
    exact False.elim (h.gap j (by omega) (by omega) d.1.1)
  have w : above a (duo a c P z i)+2=above a P :=
    duoCount p q ne (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := h.total s
  have same : ∀ t, 2*a≤t → t<2*a+(c-2) → (duo a c P z i t ↔ P t) :=
    fun t j r => duoSame (by omega) (by omega) (by omega) (by omega)
  apply Hall.done (survives q ne.symm (by omega))
  change Loss a c off (duo a c P z i)
  refine wReturn pl (duoFrame h.toFrame (by omega) (by omega))
    (fun y p => by have := b _ p; omega) ((same _ (by omega) (by omega)).mpr h.origin)
    (fun p => Nat.lt_irrefl _ (b _ p)) ?_ (by omega) ?_
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (fullAt h.high (by omega) (by omega)))
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (fullAt h.high (by omega) (by omega)))
    (h.bp.byEq (by omega) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))) ?_ s
  · unfold T
    rw [Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
      pop0 (l:=2*a+(c-3)) (by intro y l _ p; have := b _ p; omega),
      popEq (Q:=P) (fun y l u => same _ l (by omega)),Nat.add_zero]
    exact h.small s
  · unfold U; rw [popEq (Q:=P) (fun y l u => duoSame (by omega) (by omega) (by omega) (by omega))]
    exact h.low s
  intro y a' b' e p
  have g := h.cp (2*a+(y-1)) (by omega) (by omega) (by omega)
  rw [show 2*a+(y-1)+1=2*a+y by omega] at g
  exact (same _ (by omega) (by omega)).mpr (g.mp p.1.1)

end
end NearPass.Anchor
