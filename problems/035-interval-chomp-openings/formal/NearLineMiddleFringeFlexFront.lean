import NearLineMiddleFringeFlexLift
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

theorem Arc.stock (s:Size a c) (f:Arc a c r u P) : Spine.Stock a c P:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  exact f.stage.high.same (fun _ _ _=>(trimLo (by omega)).symm)

theorem Arc.headCount (f:Arc a c r u P) (v:i≤r) : U a P i=i:=by
  unfold U;rw [popfull (by intro z b d;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b;exact f.front _ (by omega))];omega

theorem Arc.next (s:Size a c) (f:Arc a c r u P) : ∃ w,Next a r P w ∧ w≤c-3:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  obtain ⟨w,⟨l,p,d⟩,j⟩:=f.stage.toPanel.next s
  exact ⟨w,⟨l,p.1,fun i g h q=>d i g h ((trimLo (by omega)).mpr q)⟩,j⟩

theorem Arc.test (s:Size a c) (f:Arc a c r u P) (w) (n:Next a r P w) (j:w≤c-3) : w%2=r%2 ↔ u=r:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  exact f.stage.test w ⟨n.1,(trimLo (by omega)).mpr n.2.1,fun _ g h q=>n.2.2 _ g h q.1⟩

theorem Arc.atZero (s : Size a c) (ll : LowLaw a c) (f : Arc a c r u P) :
    won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  have z : P a := f.front 0 (by omega)
  by_cases b : 2≤r
  · apply oddZero s ll f.toFrame z (t:=2) (by omega) (by omega) _ _
      ⟨1,by omega,⟨survives (f.front 1 b) (by omega) (by omega),fun _ _ p=>p.2 (.inl (by omega))⟩,rfl⟩
    · rw [f.headCount b]
    rw [(f.stock s).count s (by omega)];omega
  obtain ⟨w,v,J⟩:=f.next s
  have := f.stage.mode
  have d := (f.test s w v J).mpr (by omega)
  obtain ⟨m,q,g⟩:=v
  apply oddZero s ll f.toFrame z (t:=w+1) (by omega) (by omega) _ _
    ⟨w,by omega,⟨survives q (by omega) (by omega),?_⟩,by omega⟩
  rotate_left 2
  · intro z l p
    have ne : z≠0 := fun n=>p.2 (.inl (by omega))
    exact g z (by omega) l p.1
  · have e : U a P r=r := f.headCount (Nat.le_refl _)
    unfold U at *
    rw [← Nat.add_assoc,pop,ite_eq_left (show a≤a+w by omega),bit1 q,
      Gap.add _ (j:=a+r) (by omega) (by omega),pop0 (l:=a+r) (by
        intro i d u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤i by omega);exact g i (by omega) (by omega))]
    omega
  rw [(f.stock s).count s (by omega)];omega

theorem Arc.one (s : Size a c) (ol : OriginLaw a c) (f : Arc a c r u P)
    (e : r%2=0) : Hall.Answer a c (Arcs a c) (cut a c P (a+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  by_cases b : r=2 ∧ u≠r
  · exact f.extra s b.2 (.inl (by omega))
  let Q := duo a c P (a+1) a
  have v : above a Q+2=above a P :=
    duoCount (f.front 1 (by omega)) (f.front 0 (by omega)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) c
  have roof : ∀ z,Q z → z<3*a := fun z p=>by have :=p.2;unfold D at this;omega
  have far : Hall.Far a c Q :=by
    intro z p l;have :=p.2;unfold D at this;omega
  obtain ⟨i,l,d,p,o,m⟩ : ∃ i,2≤i ∧ i≤c-3 ∧ P (a+i) ∧ i%2=0 ∧ ∀ j,2≤j → j<i → ¬P (a+j) := by
    by_cases g : 2<r
    · exact ⟨2,by omega,by omega,f.front _ g,rfl,by intros;omega⟩
    obtain ⟨w,v,J⟩:=f.next s
    have z := (f.test s w v J).mpr (by omega)
    obtain ⟨l,p,t⟩:=v
    exact ⟨w,by omega,J,p,by omega,fun j x y=>t j (by omega) y⟩
  have := f.count s
  apply Or.inl
  apply done (survives (f.front 0 (by omega)) (by omega) (by omega))
  apply ol.far (P:=Q) (b:=i) (duoFrame f.toFrame (by omega) (by omega))
    roof far
    (by omega) _ ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr p,?_⟩ o
  rotate_left 1
  · intro j l g;have :=g.1.2;have h:=g.2;unfold D at this h;exact m j (by omega) l g.1.1
  unfold F
  rw [popEq (Q:=P) (fun z l d=>by
    rw [show Q=duo a c P (a+1) a from rfl,duoEq]
    exact ⟨And.left,fun p=>by have :=f.far _ l d p;unfold D;exact ⟨p,by omega⟩⟩)]
  exact f.even

theorem Arc.oddB (s : Size a c) (ll : LowLaw a c) (f : Arc a c r u P) (o : r%2=1)
    (l : 0<i) (v : i<c-2) (p : P (a+i)) (q : i<r → i%2=1) : won a c (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  have := f.count s
  apply Spine.lowAttack s ll f.toFrame (f.stock s) ((f.row _ (by omega) (by omega)).mpr (by omega))
    (by omega) (by omega) (by omega) p
  rw [Gap.add _ (j:=2*a+min r i) (by omega) (by omega),
    popfull (r:=2*a+min r i) (fun z d u=>(f.row _ d (by omega)).mpr (by omega)),
    pop0 (l:=2*a+min r i) (fun z d u p=>by have := (f.row _ (by omega) (by omega)).mp p;omega)]
  omega
end Flex
end
end NearPass.Index
