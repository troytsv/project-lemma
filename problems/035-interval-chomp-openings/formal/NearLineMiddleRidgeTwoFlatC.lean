import NearLineMiddleRidgeTwoFlat
namespace NearPass.Index.Cliff
open Interval NearRim Band Hall Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1600000



theorem Flat.short (s : Size a c) (front : Anchor.Gap.FrontLaw a c) (u : Flat a c P)
    (j : 2*a≤x) (v : x<2*a+(c-3)) (p : P x) : won a c (cut a c P x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le j
  let Q:=duo a c P (2*a+i) (a+(c-2))
  have ne :=(u.left _ (by omega) (by omega)).mp p
  have b:=u.row (a+(c-2)) (by omega) (by omega)
  have eq (z) (h : 2*a≤z) : Q z ↔ z<2*a+(c-2) ∧ z≠2*a+1 ∧ z≠2*a+i := by
    unfold Q;rw [duoEq]
    by_cases e : z<2*a+(c-2)
    · rw [u.left _ h e];unfold D;omega
    exact iff_of_false (fun p=>by have :=u.roof _ p.1;unfold D at *;omega) (by omega)
  have eb (z) (h : a≤z) (v : z<2*a) : Q z ↔ z≠a+(c-2) := by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ h v)];omega
  have frm : Frame a c Q:=duoFrame u.toFrame (by omega) (by omega)
  apply done (survives b (by omega) (by omega))
  by_cases h : i=0
  · apply (common s).hall.near (P:=Q) frm _ ((eb _ (by omega) (by omega)).mpr (by omega))
      (fun p=>by have :=(eq _ (by omega)).mp p;omega)
    · have :=cutCount (by omega) (by omega) eb;unfold above;omega
    · unfold T;rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),
        Gap.add _ (l:=2*a+2) (j:=2*a+(c-2)) (by omega) (by omega),
        pop0 (r:=2*a+2) (by intro z l t p;have :=(eq _ l).mp p;omega),
        pop0 (l:=2*a+(c-2)) (by intro z l t p;have :=(eq _ (by omega)).mp p;omega),
        popfull (fun _ l t=>(eq _ (by omega)).mpr (by omega))];omega
    intro z p;by_cases e : z<2*a
    · omega
    have :=(eq _ (by omega)).mp p;omega
  refine front (P:=Q) frm (x:=i) (by omega) (by omega) (by intro t h;rw [eb _ (by omega) (by omega)];omega) eq ?_
  intro d
  apply handleFront s
  intro j h;rw [eq _ (by omega)];omega

theorem Flat.pen (s : Size a c) (f : Flat a c P) : won a c (cut a c P (2*a+(c-3))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q:=duo a c P (2*a+(c-3)) (2*a-2)
  have eq (z) (l : 2*a≤z) (v : z<3*a-2) : Q z ↔ P z ∧ z≠2*a+(c-3) := by
    unfold Q;rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega)
  apply done (survives (f.row (2*a-2) (by omega) (by omega)) (by omega) (by omega))
  refine (Index.pen s).quiet (P:=Q) (l:=1) ⟨⟨duoFrame f.toFrame (by omega) (by omega),
    by omega,by omega,rfl,?_,?_⟩,?_,fun p=>False.elim (p.1.2 (.inl rfl)),fun _ h=>False.elim (f.hole h.1.1),
    fun _ p=>f.roof _ p.1.1⟩
  · intro i l;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.row _ (by omega) (by omega))];omega
  · intro i l;rw [eq _ (by omega) (by omega),f.left _ (by omega) (by omega)];omega
  rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
    pop0 (r:=2*a+(c-2)) (by intro z l h p;have :=(eq _ (by omega) (by omega)).mp p;omega),
    popEq (Q:=P) (fun _ l h=>(eq _ (by omega) h).trans (and_iff_left (by omega))),Nat.zero_add]
  exact f.even

theorem Flat.tail (s : Size a c) (f : Flat a c P) (l : 2*a+(c-2)≤x) (p : P x) :
    Answer a c (Flat a c) (cut a c P x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have v :=f.roof _ p
  obtain ⟨y,m,n,q,d⟩:=popOther l v p f.even
  let Q:=duo a c P x y
  have e (z) (j : a≤z) (t : z<2*a+(c-2)) : Q z ↔ P z :=duoSame (by omega) (by omega) (by omega) (by omega)
  have :=duoCount (a:=a) p q (Ne.symm d) l v m n (by omega) c
  have :=f.even
  refine .inr ⟨_,survives q d (by omega),show Flat a c Q from
    ⟨⟨duoFrame f.toFrame (by omega) (by omega),
      fun _ l h=>(e _ l (by omega)).mpr (f.row _ l h),
      fun _ j u=>(e _ (by omega) u).trans (f.left _ j u),fun _ p l=>f.high _ p.1.1 l⟩,
      by unfold Q;omega,fun p=>f.hole p.1.1,fun _ p=>f.roof _ p.1.1⟩⟩

#print axioms Flat.short
#print axioms Flat.pen
end
end NearPass.Index.Cliff
