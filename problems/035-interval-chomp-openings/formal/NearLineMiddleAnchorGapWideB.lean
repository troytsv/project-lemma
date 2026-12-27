import NearLineMiddleAnchorGapWideEarly
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Hot.tailB (s : Size a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Hot a c h y t P) (l : 2≤i) (u : i<a) (p : P (a+i)) :
    won a c (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  let Q := cut a c P (a+i)
  have q0 : Q (2*a) := survives f.c0 (by omega) (by omega)
  have q1 : Q (2*a+1) := survives f.c1 (by omega) (by omega)
  have b0 : Q a := survives (f.prefixB 0 (by omega)) (by omega) (by omega)
  have eb : above a Q%2=0 := by
    have r : above a Q+1=above a P := dPop (by omega) (by omega) (by omega) p
    omega
  have odd : i≤h → F a c Q%2=1 := by
    intro v
    unfold F
    rw [popEq (Q:=P) (fun z d u=>by
      unfold Q;rw [bMove s (by omega) (by omega) (by omega) (by omega)]
      exact ⟨And.left,fun p=>by have := f.far z d p;exact ⟨p,by omega⟩⟩)]
    exact f.count
  by_cases cse : i=2 ∨ F a c Q%2=0
  · have e : T a Q a%2=1 := by
      rw [counts s]
      rcases cse with g|g
      · subst i
        have v : L a c Q=2 := by
          unfold L
          rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),
            popfull (r:=2*a+2) (fun z l u=>by rcases show z=2*a ∨ z=2*a+1 by omega with rfl|rfl <;> assumption),
            pop0 (l:=2*a+2) (fun z l u p=>by have w:=p.2;unfold D at w;omega)]
          omega
        have := odd (by omega);omega
      have gt : h<i := by
        apply Classical.byContradiction;intro b;have := odd (by omega);omega
      have v : L a c Q=L a c P := by
        apply popEq
        intro z d u
        exact ⟨And.left,fun p=>survives p (by omega) (by
          by_cases e : z<2*a+h
          · omega
          exact False.elim (f.near z (by omega) u p))⟩
      have := f.ec s;omega
    apply done q0
    apply (tl (P:=cut a c Q (2*a)) ⟨(f.toFrame.keep (by omega)).keep (by omega),
      fun z g=>f.roof s z g.1.1,survives b0 (by omega) (by omega),fun g=>g.2 (.inl rfl)⟩).mpr
    have n : above a (cut a c Q (2*a))=above a Q := cPop (by omega) (by omega)
    have m : T a (cut a c Q (2*a)) a+1=T a Q a := dPop (by omega) (by omega) (by omega) q0
    apply oddMin (b:=1) (by omega) (by omega) _ rfl
    exact ⟨⟨by omega,survives q1 (by omega) (by omega)⟩,fun j v=>by
      have w:=v.2.2;unfold D at w;omega⟩
  have d : i≠2 := fun g=>cse (.inl g)
  have z : F a c Q%2≠0 := fun g=>cse (.inr g)
  apply Pen.clearToOdd (P:=Q) s ol (f.toFrame.keep (by omega)) b0 q0 (fun z p=>f.roof s z p.1) eb
    (fun p=>f.last p.1) (by omega) (survives (f.prefixB 1 (by omega)) (by omega) (by omega))
    (survives (f.prefixB 2 (by omega)) (by omega) (by omega))
  intro j g;have := f.far _ (by omega) g.2.1;omega
end
end NearPass.Anchor.Gap
