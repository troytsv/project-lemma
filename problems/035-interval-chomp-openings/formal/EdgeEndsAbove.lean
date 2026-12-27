import EdgeEndsDefs
namespace EdgeEnds
open Interval Rim EdgePass
noncomputable section
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

theorem MinZ.lower (s : Size a c) (u : MinZ a c t P) (d : Floor a c P) :
    P (t-a) ∧ 3≤t-a ∧ t-a<c+1 ∧ Z a c (cut a c P (t-a))=0 := by
  have := s.width; have := s.offset
  obtain ⟨l,r,p,h⟩ := u
  refine ⟨d.link t ⟨by omega,r⟩ p _ (by omega) (by omega), by omega,by omega,?_⟩
  apply pop0; intro z i j q
  have e := q.2; unfold D at e
  exact h z i (by omega) q.1

theorem MinZ.after (_s : Size a c) (u : MinZ a c t P) (l : t<x+a) (h : x≠t) :
    MinZ a c t (cut a c P x) :=
  ⟨u.1,u.2.1,survives u.2.2.1 (Ne.symm h) l,fun z i j v => u.2.2.2 z i j v.1⟩

theorem MinZ.above (s : Size a c) (d : Floor a c P) (u : MinZ a c t P)
    (n : N c P%2 ≠ (t-a-2)%2) :
    ∃ y, 3≤y ∧ y<c+1 ∧ P y ∧ MinZ a c t (cut a c P y) ∧ Z a c (cut a c P y)=1 := by
  have := s.width; have := s.offset
  obtain ⟨l,r,p,mn⟩ := u
  have k : pop P 3 (t-a+1)=t-a+1-3 := by
    apply popfull
    intro z i j; exact d.link t ⟨by omega,r⟩ p z i (by omega)
  unfold N at n
  rw [popAdd _ (show 3≤t-a+1 by omega) (show t-a+1≤c+1 by omega),k] at n
  obtain ⟨y,i,j,v,mi⟩ := popMin (show pop P (t-a+1) (c+1) ≠ 0 by omega)
  have w := MinZ.after (x:=y) s (show MinZ a c t P from ⟨l,r,p,mn⟩) (by omega) (by omega)
  refine ⟨y,by omega,j,v,w,popSingle (by omega) r w.2.2.1 ?_⟩
  intro z f g h
  have q := h.2; unfold D at q
  by_cases e : z<t
  · exact False.elim (mn z f e h.1)
  by_cases ne : z=t
  · exact ne
  exact False.elim (mi (z-a) (by omega) (by omega) (d.link z ⟨f,g⟩ h.1 _ (by omega) (by omega)))

#print axioms MinZ.above
end
end EdgeEnds
