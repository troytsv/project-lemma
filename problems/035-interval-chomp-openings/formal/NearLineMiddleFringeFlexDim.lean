import NearLineMiddleFringeFlexKeep
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex
theorem turnDim (s : Size a c) (f : Stage a c r u P)
    (l : 3*a≤z) (d : z<3*a+u) (p : P z) :
    ∃ i,3*a≤i ∧ i+1<3*a+u ∧ P i ∧ P (i+1) ∧ (z=i∨z=i+1) ∧ Stage a c r u (duo a c P i (i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  have g := f.mode
  obtain ⟨m,n⟩:=f.run
  obtain ⟨i,b,v,q,t,w,k'⟩:=n.partner l d p
  let Q := duo a c P i (i+1)
  have eq : ∀ j,j<3*a → (Q j ↔ P j) := fun _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  have a' : Panel a c r Q := by
    refine ⟨duoFrame f.toFrame (by omega) (by omega),f.pos,f.top,
      f.high.same (fun _ _ _=>eq _ (by omega)),fun _ _=>(eq _ (by omega)).mpr (f.prefixB _ (by omega)),
      fun m p=>f.gap m p.1.1,?_,fun z d l=>(eq _ l).trans (f.row _ d l),fun z p=>f.roof _ p.1.1⟩
    intro j h u;unfold U;rw [popEq (Q:=P) (fun _ _ _=>eq _ (by omega))]
    exact f.balance _ h (u.imp id (fun g p=>g ((eq _ (by omega)).mpr p)))
  refine ⟨i,b,v,q,t,w,a',?_,fun z b p=>f.endD _ b p.1.1,
    ⟨_,k' Q (fun _ _ _=>duoBefore (by omega) (by omega))⟩,?_⟩
  · rcases f.mode with y|⟨g,h,p⟩
    · exact .inl y
    exact .inr ⟨g,h,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr p⟩
  rintro w ⟨g,p,d⟩
  have hi : w≤c-3 := by
    apply Classical.byContradiction;intro k
    exact d _ f.top (by omega) (a'.high.edge s)
  exact f.test _ ⟨g,p.1.1,fun _ u k p=>d _ u k ((eq _ (by omega)).mpr p)⟩
theorem Arc.fourth (s : Size a c) (f : Arc a c r u P)
    (l : 3*a≤z) (p : P z) : Hall.Answer a c (Arcs a c) (cut a c P z) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  by_cases d : z<3*a+u
  · obtain ⟨i,b,v,q,t,w,k'⟩:=turnDim s f.stage l d ((trimHi l).mpr p)
    exact again q.1 t.1 (by omega) (by omega)
      (by omega) w ⟨_,_,f.keep s (.inr b) (.inr (by omega)) (by omega) k'⟩
  have := f.roof z p
  have m : z≤3*a+u := by apply Classical.byContradiction;intro h;exact f.stage.endD z (by omega) ((trimHi l).mpr p)
  exact f.extra s (by omega) (.inr (by omega))

theorem Arc.high (s : Size a c) (f : Arc a c r u P)
    (l:2*a+k a c≤z) (d:z<3*a) (p:P z) : Hall.Answer a c (Arcs a c) (cut a c P z):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  obtain ⟨i,j,⟨g,h,t',p,q',_⟩,m⟩ := arrange p l d f.even
  exact again p q' (by omega) (by omega) (by omega) m ⟨_,_,f.out s g h t' p q'⟩

end Flex
end
end NearPass.Index
