import NearLineMiddleRidgeTwoFlatC
namespace NearPass.Index.Cliff
open Interval NearRim Band Hall Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1600000


theorem Flat.win (s : Size a c) (sw : Hinge.GuardedLaw a c) (front : Anchor.Gap.FrontLaw a c)
    (f : Flat a c P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply Anchor.solve (Flat a c) _ f
  intro Q u
  refine ⟨fun z p=>by have :=u.roof _ p;omega,LowC.lowQuiet s (lowLaw s) (Table.highRule s)
    u.toFrame (u.row _ (by omega) (by omega)) (fun _=>u.row _ (by omega) (by omega))
    (by unfold U;rw [popfull (fun _ l v=>u.row _ l (by omega))];omega),?_⟩
  intro z l p
  by_cases v : 2*a+(c-2)≤z
  · exact u.tail s v p
  apply Or.inl
  by_cases h : z=2*a+(c-3)
  · subst z;exact u.pen s
  by_cases e : 2*a≤z
  · exact u.short s front e (by omega) p
  by_cases j : z=2*a-2 ∨ z=2*a-1
  · rcases j with rfl|rfl
    · exact fun d=>(recursion.mp d).2 ⟨_,(u.finalB s).1⟩
    exact fun d=>(recursion.mp d).2 ⟨_,(u.finalB s).2⟩
  by_cases b : a+(c-2)≤z
  · exact fun d=>u.highB s b (by omega) ⟨p,d⟩
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
  by_cases t : 3≤i ∧ i%2=1
  · have n : ¬Q (3*a-1):=fun q=>by have :=u.roof _ q;omega
    exact fun d=>u.toHead.lowB s sw t.1 (by omega) t.2 (fun _=>n) (.inl n) ⟨p,d⟩
  exact fun d=>u.small s (by omega) (by omega) ⟨p,d⟩

#print axioms Flat.win
end
end NearPass.Index.Cliff
