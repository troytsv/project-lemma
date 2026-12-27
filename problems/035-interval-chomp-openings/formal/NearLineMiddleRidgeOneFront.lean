import NearLineMiddleRidgeOneProng
import NearLineMiddleAnchorGapFrontSpec
import NearLineMiddleAnchorGapCenter
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem handleFront (s : Size a c)
    (g : ∀ i,i<c-2 → (P (2*a+i) ↔ i≠1 ∧ i≠2)) : Anchor.Gap.HandleFront a c P := by
  have := s.width;have := s.offset;have := s.even;have ke : k a c=a+1-c := rfl
  intro Q f low n high eq roof y l r t
  have b (z : Nat) (d : 2*a≤z) (e : z<2*a+(c-2)) : Q z ↔ z≠2*a+1 ∧ z≠2*a+2 := by
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le d
    rw [eq _ (by omega),g _ (by omega)];omega
  have near (z : Nat) (d : a≤z) (e : z<a+(c-2)) : Q z := by
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le d
    exact low _ (by omega)
  have w : 4≤y ∧ y≤c-4 ∧ y%2=0 := by
    by_cases j : y≤3
    · have t' : T a Q y=1:=popSingle (x:=2*a) (by omega) (by omega)
        ((b _ (by omega) (by omega)).mpr (by omega))
        (by intro z l r p;have:=(b _ l (by omega)).mp p;omega)
      omega
    have m:=popDrop (P:=fun z=>z≠2*a+1) (Q:=Q) (x:=2*a+2)
      (by omega : 2*a≤2*a+2) (by omega : 2*a+2<2*a+y) (by omega)
      (fun _ d e=>b _ d (by omega))
    have j : pop (fun z=>z≠2*a+1) (2*a) (2*a+y)+1=2*a+y-2*a :=
      cutCount (x:=2*a+1) (by omega) (by omega) (fun _ _ _=>Iff.rfl)
    unfold T at t;omega
  have q:=high (2*a-2) (by omega) (by omega)
  have m : above a (duo a c Q (a+y) (2*a-2))+2=above a Q:=duoCount
    (low y r) q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  refine done (survives q (by omega) (by omega)) (Prong.good (P:=duo a c Q (a+y) (2*a-2)) (h:=y) s
    ⟨duoFrame f (by omega) (by omega),w.1,w.2.1,w.2.2,?_,?_,by omega,?_⟩)
  · intro z d e;rw [duoBefore (by omega) (by omega),and_iff_right (near _ d e)];omega
  · intro z d e;rw [duoBefore (by omega) (by omega),and_iff_right (high _ d e)];omega
  intro z d
  by_cases j : z<2*a+(c-2)
  · rw [duoEq,b _ d j];unfold D;omega
  exact iff_of_false (by intro p;have := roof _ p.1.1;have := p.1.2;unfold D at this;omega) (by omega)

#print axioms handleFront
end
end NearPass.Index
