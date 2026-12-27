import NearLineMiddleAnchorReserveNear
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Panel.core (s : Size a c) (f : Panel a c r P)
    (o : r%2=0) (p : P i) (q : P j)
    (w : (a+2≤i ∧ i<a+(c-2) ∧ j=a+2*(c-1) ∧ t=c-2) ∨
         (i=a+(c-3) ∧ a+k a c≤j ∧ j<2*a-1 ∧ t=c-2) ∨
         (a+(c-2)≤i ∧ i<a+k a c ∧ j=2*a-2 ∧ t=c-3))
    (l : x=min r (i-a)) (e : x%2=0) :
    Core a c x x t (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  let Q := duo a c P i j
  have n := f.count s
  have eb : above a Q+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have row : ∀ z,2*a≤z → (Q z ↔ z<2*a+x) := by
    intro z d
    unfold Q;rw [duoEq]
    by_cases v : z<3*a
    · rw [f.row _ d v];unfold D;omega
    exact iff_of_false (fun p=>by have := f.roof _ p.1;have h:=p.2.2;unfold D at h;omega) (by omega)
  have last : Q (2*a-1) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.high.high s (by omega) (by omega))
  have full : ∀ z,a≤z → z<a+x → Q z := by
    intro z d v;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le d
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB z (by omega))
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,e,by omega,e,
    by change above a Q%2=0;omega,?_,?_,row⟩,by omega,by omega,by omega,last,?_,?_,?_⟩
  · intro g;have d :=g.1.2;unfold D at d;have eq : x=r := by omega
    exact f.gap (by omega) (eq ▸ g.1.1)
  · intro z d v y; exact iff_of_true (full _ d v) (full _ (by omega) (by omega))
  · by_cases u : t=c-2
    · subst t
      have m : U a Q (c-2)+1=U a P (c-2) :=
        popDrop (by omega) (by omega) p (fun z l u=>by
          unfold Q;rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega))
      change U a Q (c-2)%2=0;omega
    have d : t=c-3 := by omega
    subst t
    have m : U a Q (c-3)=U a P (c-3) :=
      popEq (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
    have := f.balance _ (Nat.le_refl _) (.inl rfl)
    change U a Q (c-3)%2=0;omega
  · apply popSingle (by omega) (by omega) last
    intro z l u h;have d:=h.2;unfold D at d;omega
  have m := f.high.count (i:=x) s (by omega)
  by_cases u : a+k a c+x≤j
  · have b : H a c Q x+1=H a c P x :=
      popDrop u (by omega) q (fun z l u=>by
        unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (show z≠i by omega)])
    change 2≤H a c Q x;omega
  have b : H a c Q x=H a c P x :=
    popEq (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
  change 2≤H a c Q x;omega
end
end NearPass.Anchor.Reserve
