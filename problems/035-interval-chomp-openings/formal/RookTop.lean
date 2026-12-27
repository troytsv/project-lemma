import Rook
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem Rook.exchange (s : Rook a c r m t P) (p : top a P i) (h : r≤i)
    (q : top a P j) (k : r≤j) (d : i≠j) :
    Rook a c r m t (duo a c P (2*a+i) (2*a+j)) := by
  have y := (s.touch i j).mpr ⟨q,Ne.symm d⟩
  have b := s.upLoss h p
  have v := (s.stay (by omega)).upLoss k y
  refine ⟨(s.skim i).skim j,s.big,s.last,?_,fun n m u => s.upper n m u.1.1,?_⟩
  · intro n u
    unfold duo
    rw [(s.stay (by omega)).touch j n,s.touch i n,and_iff_left (by omega),
      and_iff_left (by omega),s.bottom n u]
    omega
  intro e z
  unfold duo at e
  exact s.clearEnd (by omega) z.1.1

theorem Rook.bump (s : Rook a c r m t P) (e : above a r P%2=1)
    (p : top a P i) (h : r≤i)
    (v : ∀ j, r≤j → top a P j → j≤i) :
    Rook a c r m t (duo a c P (2*a+i) (2*a+(m-2))) := by
  have := s.away; have := s.big
  have g := s.upLoss h p
  have f : above a r (duo a c P (2*a+i) (2*a+(m-2)))=above a r (cut a c P (2*a+i)) := by
    apply popEq; intro j l _
    rw [duo,(s.stay (by omega)).touch,and_iff_left (by omega)]
  have d := s.upper i h p
  refine ⟨(s.skim i).skim _,s.big,s.last,?_,fun n m u => s.upper n m u.1.1,?_⟩
  · intro n u
    rw [f]
    rw [duo,(s.stay (by omega)).touch,s.touch i n,and_iff_left (show n≠i by omega),s.bottom n u]
    omega
  intro _ z
  have := v _ (by omega) z.1.1
  exact z.1.2 (.inl (by omega))

theorem Rook.moveC (σ : Pass a c) (s : Rook a c r m t P) (p : top a P i)
    (ih : ∀ y, cut a c P (2*a+i) y → Rook a c r m t (duo a c P (2*a+i) y) →
      Loss a c σ.J (duo a c P (2*a+i) y)) : failed a c σ.J P (2*a+i) := by
  have := s.away; have := s.big
  by_cases l : i<r
  · rcases (s.bottom i l).mp p with k|⟨k,e⟩
    · exact s.home σ k
    subst i
    obtain ⟨j,d,_,q,w⟩ := Gap.popmax (show above a r P≠0 by omega)
    have g := (s.touch (m-2) j).mpr ⟨q,by omega⟩
    apply reply g; apply ih _ g
    rw [swap]
    apply s.bump e q d
    intro i h p
    exact Nat.le_of_not_gt fun v => w _ v (s.topLt p) p
  by_cases ne : ∃ j, r≤j ∧ top a P j ∧ j≠i
  · obtain ⟨j,h,q,d⟩ := ne
    have g := (s.touch i j).mpr ⟨q,d⟩
    exact reply g (ih _ g (s.exchange p (by omega) q h (Ne.symm d)))
  have v : ∀ j, r≤j → top a P j → j=i :=
    fun j h q => Classical.byContradiction fun u => ne ⟨j,h,q,u⟩
  have e : above a r P%2=1 := by
    have n : above a r P=1 := popSingle (by omega) (s.topLt p) p (fun j h _ => v j h)
    omega
  have d := (s.bottom (m-2) (by omega)).mpr (.inr ⟨rfl,e⟩)
  have g := (s.touch i _).mpr ⟨d,by omega⟩
  exact reply g (ih _ g (s.bump e p (by omega) (fun j h q => Nat.le_of_eq (v j h q))))
#print axioms Rook.moveC
end
end Layers
