import NearLineMiddleAnchorGapCut
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Gate.dart (s : Size a c) (g : Gate a c P)
    (f : Branch a c y Q) (same : ∀ z,2*a≤z → z<2*a+y → (Q z ↔ P z))
    (e : T a P y%2=0) : Dart a c 2 Q := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high
  have regular : Ribbon P (2*a+3) (2*a+y) → Dart a c 2 Q := by
    intro r
    refine ⟨2,by omega,by omega,f.c2,?_⟩
    intro R m;refine ⟨?_,.inl rfl⟩
    apply Ribbon.join (i:=2*a+3) _ _ (by omega) (by omega)
    · apply Ribbon.empty
      intro z l u p
      obtain ⟨q,n⟩ := (m _ l (by omega)).mp p
      exact f.c1 (by rwa [show 2*a+1=z by omega])
    apply Ribbon.join (i:=2*a+y) _ _ (by omega) (by omega)
    · exact r.byEq (fun z l u=>(m _ (by omega) (by omega)).trans
        ((and_iff_left (by omega)).trans (same z (by omega) u)))
    exact Ribbon.empty (fun z l v q=>by have := f.roof _ ((m _ (by omega) v).mp q).1;omega)
  have j := g.three
  unfold T at e j
  rw [Gap.add _ (j:=2*a+3) (by omega) (by omega)] at e
  rcases g.run with r|⟨x,b,t,d,m⟩
  · exact regular (r.keep (by omega) (by omega))
  by_cases h : y≤x
  · have z : pop P (2*a+3) (2*a+y)=2*a+y-(2*a+3) := popfull (by
      intro z l u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
      exact (m _ (by omega)).mpr (by omega))
    apply regular;apply Ribbon.block _ (by omega)
    intro z l u v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    rw [Nat.add_assoc,m _ (by omega),m _ (by omega)];omega
  have v : pop P (2*a+3) (2*a+y)+1=2*a+y-(2*a+3) :=
    Spine.missingCount (i:=2*a+x) (by omega) (by omega) (by
      intro z l v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
      rw [m _ (by omega)];omega)
  refine ⟨y-1,by omega,by omega,(same _ (by omega) (by omega)).mpr ((m _ (by omega)).mpr (by omega)),?_⟩
  intro R k';refine ⟨?_,.inl rfl⟩
  have row : ∀ z,2*a+1≤z → z<2*a+k a c →
      (R z ↔ z≠2*a+1 ∧ z≠2*a+x ∧ z<2*a+(y-1)) := by
    intro z l v;rw [k' _ l v]
    by_cases d : z<2*a+y
    · rw [same _ (by omega) d]
      obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
      rw [m _ (by omega)];omega
    exact iff_of_false (fun q=>d (f.roof _ q.1)) (by omega)
  apply Ribbon.join (i:=2*a+2) _ _ (by omega) (by omega)
  · exact Ribbon.empty (by intro z l u;rw [row _ l (by omega)];omega)
  apply Ribbon.join (i:=2*a+x) _ _ (by omega) (by omega)
  · apply Ribbon.block _ (by omega);intro z l u q;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  apply Ribbon.join (i:=2*a+x+1) _ _ (by omega) (by omega)
  · exact Ribbon.empty (by intro z l u;rw [row _ (by omega) (by omega)];omega)
  apply Ribbon.join (i:=2*a+(y-1)) _ _ (by omega) (by omega)
  · apply Ribbon.block _ (by omega);intro z l u q;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  exact Ribbon.empty (by intro z l u;rw [row _ (by omega) u];omega)

end
end NearPass.Anchor.Gap
