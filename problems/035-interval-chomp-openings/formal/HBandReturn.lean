import HBand
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

def shieldPair (c i x y b t e : Nat) (a r : Nat) :=
  (x<i ∧ y<i ∧ (x=0 ∨ y=0) ∧ b=r+i ∧ t=a ∧ e=c-1) ∨
  (i<x ∧ x≠2*c-3 ∧ y=2*c-3 ∧ b=0 ∧ t=i ∧ e=0) ∨
  ((x=2*c-3 ∧ y=0 ∨ x=0 ∧ y=2*c-3) ∧ b=0 ∧ t=0 ∧ e=1)

theorem shield (g : Frame a c r d) (wide : 4*c≤a+4) (s : Band a c r d i P)
    (p : P x) (u : x<a) (n : y≠x) (sy : shieldPair c i x y b t j a r)
    (e : bs a P b t%2=0) : goodAt a c (triple a) (cut a c P x) y := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have := s.early; have := s.two
  unfold shieldPair at sy
  have v : cut a c P x y :=
    (hkeep u (by omega)).mpr ⟨s.keep _ (by omega) (by omega) (.inl (by omega)),n⟩
  have ff (z) (l : a≤z) :
      duo a c P x y z ↔ P z ∧ a+b≤z ∧ z<a+t := by
    rw [duo_eq]
    apply and_congr_right; intro q
    have := s.slot g l q; unfold Gone D; omega
  have sh (z) (p : duo a c P x y z) : z<2*a := by
    by_cases h : a≤z
    · have := (ff z h).mp p; omega
    omega
  have zt : Thin a c r d (duo a c P x y) := by
    refine ⟨next (next s.row _) _,mt (sameGuard g (x:=y) (.inl (by omega))).mp
      (s.one g x),?_,fun z p=>by have := sh z p; omega,?_⟩
    · have := s.level
      have := bd u p c
      have := bd (a:=a) (by omega) v c
      unfold duo; omega
    intro z l w
    have := (ff z l).mp w
    refine ⟨j,by omega,⟨⟨s.keep _ (by omega) (by omega) (.inl (by omega)),
      by unfold D; omega⟩,by unfold D; omega⟩,?_⟩
    intro z k p; have := (ff z k).mp p; unfold D; omega
  refine ⟨v,(peel g zt).mpr ⟨?_,?_⟩⟩
  · rw [Gap.intervalPop P _ (by omega) (by omega) (fun z l _=>ff z l),offsetPop]
    exact e
  rw [pop0 (by intro z l _ p; have := sh z p; omega)]

end
end EvenH
