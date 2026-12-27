import EdgeFinishA
namespace Rim.EdgeFinish
open Interval EdgePass EdgeEnds
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem Endgame.toU (s : Size a c) (u : Endgame a c P) (hx : rim a x)
    (hy : (a+c+2≤y ∧ y<2*a ∧ (x=a ∨ ¬P (2*a))) ∨
      (y=3*a ∧ x=a+1 ∧ P (2*a))) : UCase a c (duo a c P x y) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  unfold rim at hx
  have same : ∀ i, i<2*a → (duo a c P x y i ↔ initial a c i ∧ i≠a+c-1 ∧ x≠i ∧ y≠i) := by
    intro i l; rw [duo_eq,u.before _ l]; unfold Gone D initial hole
    omega
  have et := dropHeads (P:=P) (x:=y) s (by omega) (by omega) hx
    (u.mid s (by omega) (by omega) (by omega))
  rw [swapped] at et
  have h := u.data s
  refine ⟨⟨floorD s (u.floor s) (by omega) (by omega) (by omega) (by omega),
    (u.shut.after s _).after s _,?_,?_,by omega,?_⟩,by omega,?_,?_⟩
  · intro i l; rw [same _ (by omega)]; unfold initial hole; omega
  · rw [same _ (by omega)]; unfold initial hole; omega
  · intro i pi
    have k := u.shape s pi.1.1
    have ne := fun (e : i=3*a) => u.tip.mp (show P (3*a) from e ▸ pi.1.1)
    unfold initial hole at k; unfold plain; unfold duo cut D at pi
    by_cases l : i=3*a
    · have := ne l; omega
    omega
  · intro i l r; rw [same _ (by omega)]; unfold initial hole; omega
  rw [pop,ite_eq_left (by omega)]
  rcases hy with ⟨l,r,k⟩|⟨rfl,rfl,v⟩
  · have no : ¬duo a c P x y (2*a) := by
      intro pi; rcases k with e|e
      · unfold duo cut D at pi; omega
      exact e pi.1.1
    have sz : pop (duo a c P x y) (a+c+2) (2*a)+1 = pop P (a+c+2) (2*a) := by
      apply popDrop l r (u.mid s (by omega) r (by omega))
      intro i v w; rw [same i w,u.before i w]; unfold initial hole; omega
    rw [popfull (P:=P) (by intro i l' r'; exact u.mid s (by omega) r' (by omega))] at sz
    rw [bit0 no]; omega
  have yes : duo a c P (a+1) (3*a) (2*a) := (duo_eq ..).mpr ⟨v,by unfold Gone D; omega⟩
  rw [bit1 yes,popfull (by intro i l r; rw [same i r]; unfold initial hole; omega)]
  omega

theorem Endgame.toLeft (s : Size a c) (e : Support a c) (u : Endgame a c P)
    (l : a+2≤x) (r : x≤a+c+1) (p : P x) (st : Strips a c) :
    Good a c (duo a c P x a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  have q := u.mid (x:=a) s (by omega) (by omega) (by omega)
  have d : ¬D a c x a := by unfold D; omega
  have zz := cntZ (by omega) (by omega) p q d
  have h := u.data s
  have same : ∀ i, i<2*a → (duo a c P x a i ↔ initial a c i ∧ i≠a+c-1 ∧ x≠i ∧ a≠i) := by
    intro i m; rw [duo_eq,u.before _ m]; unfold Gone D initial hole; omega
  have hi : ∀ i, duo a c P x a i → i<2*a := by
    intro i pi
    have k := u.zone i pi.1.1; unfold duo cut D at pi; omega
  have w : ∀ i, a+c+2≤i → i<2*a → duo a c P x a i := by
    intro i v k; rw [same _ k]; unfold initial hole; omega
  have b : Shut a c (duo a c P x a) := (u.shut.after s x).after s a
  have f := floorD (x:=x) (y:=a) s (u.floor s) (by omega) (by omega) (by omega) (by omega)
  have g : AllLow a c (duo a c P x a) := by
    intro i v; rw [same _ (by omega)]; unfold initial hole; omega
  have h1 : ∀ i, duo a c P x a i → plain a c i ∨ (a+c+1≤i ∧ i≤2*a) := by
    intro i pi; have k := u.shape s pi.1.1; have := hi i pi
    unfold plain; unfold initial hole at k; omega
  have va : ¬duo a c P x a a := fun i => i.2 (.inl rfl)
  have vb : duo a c P x a (a+1) := by rw [same _ (by omega)]; unfold initial hole; omega
  have et : edge a (duo a c P x a)=1 := by unfold edge; rw [bit0 va,bit1 vb]
  by_cases j : x=a+c+1
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)] at zz
    have t : toe a (duo a c P x a)=1 := by
      apply bit1; rw [same _ (by omega)]; unfold initial hole; omega
    apply e.leftGap b f g _ va vb t (by omega) w
    intro i pi; have k := hi i pi; have y := h1 i pi; unfold plain at y ⊢; unfold duo cut D at pi; omega
  rw [ite_eq_left (by omega),ite_eq_right (by omega)] at zz
  have hub : Hub a c (duo a c P x a) :=
    ⟨f,b,g,by rw [same _ (by omega)]; unfold initial hole; omega,et,h1⟩
  by_cases v : x=a+2
  · apply vGood s st e.toBaseSupport hub _ hi
    · intro i k m; rw [same _ (by omega)]; unfold initial hole; omega
    · rw [popfull w]; omega
    apply bit0; rw [same _ (by omega)]; omega
  exact wGood s e hub va vb (bit1 (by rw [same _ (by omega)]; unfold initial hole; omega))
    (by omega) hi w

#print axioms Endgame.toU
#print axioms Endgame.toLeft

end
end Rim.EdgeFinish
