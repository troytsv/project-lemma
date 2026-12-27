import NearLineMiddleAnchorReserveMoves
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Stage.atZero (s : Size a c) (ll : LowLaw a c) (f : Stage a c r u P) :
    won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  have z : P a := f.prefixB 0 (by omega)
  by_cases b : 2≤r
  · apply oddZero s ll f.toFrame z (t:=2) (by omega) (by omega) _ _
      ⟨1,by omega,⟨survives (f.prefixB 1 b) (by omega) (by omega),fun _ _ p=>p.2 (.inl (by omega))⟩,rfl⟩
    · rw [f.toPanel.front b]
    rw [f.high.count s (by omega)];omega
  obtain ⟨w,v,j⟩:=f.toPanel.next s
  have := f.mode
  have d := (f.test w v).mpr (by omega)
  obtain ⟨m,q,g⟩:=v
  apply oddZero s ll f.toFrame z (t:=w+1) (by omega) (by omega) _ _
    ⟨w,by omega,⟨survives q (by omega) (by omega),?_⟩,by omega⟩
  rotate_left 2
  · intro z l p
    have ne : z≠0 := fun n=>p.2 (.inl (by omega))
    exact g z (by omega) l p.1
  · have e : U a P r=r := f.toPanel.front (Nat.le_refl _)
    unfold U at *
    rw [← Nat.add_assoc,pop,ite_eq_left (show a≤a+w by omega),bit1 q,
      Gap.add _ (j:=a+r) (by omega) (by omega),pop0 (l:=a+r) (by
        intro i d u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤i by omega);exact g i (by omega) (by omega))]
    omega
  rw [f.high.count s (by omega)];omega

theorem Stage.one (s : Size a c) (ol : OriginLaw a c) (f : Stage a c r u P)
    (e : r%2=0) : Hall.Answer a c (Family a c) (cut a c P (a+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  by_cases b : r=2 ∧ u≠r
  · exact f.extra s b.2 (.inl (by omega))
  let Q := duo a c P (a+1) a
  have v : above a Q+2=above a P :=
    duoCount (f.prefixB 1 (by omega)) (f.prefixB 0 (by omega)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) c
  have roof : ∀ z,Q z → z<2*a := by
    intro z p
    by_cases d : z<3*a
    · by_cases l : z<2*a
      · exact l
      have := (f.row _ (by omega) d).mp p.1.1;have w:=p.2;unfold D at w;omega
    have := p.2;unfold D at this;omega
  obtain ⟨i,l,d,p,o,m⟩ : ∃ i,2≤i ∧ i≤c-3 ∧ P (a+i) ∧ i%2=0 ∧ ∀ j,2≤j → j<i → ¬P (a+j) := by
    by_cases g : 2<r
    · exact ⟨2,by omega,by omega,f.prefixB _ g,rfl,by intros;omega⟩
    obtain ⟨w,v,d⟩:=f.toPanel.next s
    have z := (f.test w v).mpr (by omega)
    obtain ⟨l,p,t⟩:=v
    exact ⟨w,by omega,d,p,by omega,fun j x y=>t j (by omega) y⟩
  have := f.toPanel.count s
  apply Or.inl
  apply done (survives (f.prefixB 0 (by omega)) (by omega) (by omega))
  apply ol.far (P:=Q) (b:=i) (duoFrame f.toFrame (by omega) (by omega))
    (fun z p=>by have :=roof z p;omega) (fun z p l=>by have:=roof z p;omega)
    (by omega) _ ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr p,?_⟩ o
  rotate_left 1
  · intro j l g;have :=g.1.2;have h:=g.2;unfold D at this h;exact m j (by omega) l g.1.1
  unfold F;rw [pop0 (fun z l _ p=>by have :=roof z p;omega)]

theorem Panel.oddB (s : Size a c) (ll : LowLaw a c) (f : Panel a c r P) (o : r%2=1)
    (l : 0<i) (v : i<c-2) (p : P (a+i)) (q : i<r → i%2=1) : won a c (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  have := f.count s
  apply Spine.lowAttack s ll f.toFrame f.high ((f.row _ (by omega) (by omega)).mpr (by omega))
    (by omega) (by omega) (by omega) p
  rw [Gap.add _ (j:=2*a+min r i) (by omega) (by omega),
    popfull (r:=2*a+min r i) (fun z d u=>(f.row _ d (by omega)).mpr (by omega)),
    pop0 (l:=2*a+min r i) (fun z d u p=>by have := (f.row _ (by omega) (by omega)).mp p;omega)]
  omega
end
end NearPass.Anchor.Reserve
