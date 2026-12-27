import HYSelect
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem xReply (g : Frame a c r d) (s : YField a c r d P) (px : P (a-3))
    (w : (i=0 ∧ j=c-1 ∧ b=r ∧ t=a-3) ∨
         (0<i ∧ c-4≤i ∧ i≤c-1 ∧ j=0 ∧ b=0 ∧ t=i)) (m : bs a P b t%2=0) :
    goodAt a c (triple a) (cut a c P (a-3)) i := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have u : i<d := by omega
  have v : cut a c P (a-3) i := (before (by omega)).mpr (s.core i u)
  have sh (z) (p : duo a c P (a-3) i z) : z<2*a := by
    by_cases h : 2*a≤z
    · have := s.roof z h p.1.1
      have := p.2; unfold D at this; omega
    omega
  have bounds (z) (e : a≤z) (k : z<2*a) :
      duo a c P (a-3) i z ↔ P z ∧ a+b≤z ∧ z<a+t := by
    unfold duo cut D; apply Iff.intro
    · rintro ⟨⟨p,h⟩,q⟩; exact ⟨p,by omega,by omega⟩
    rintro ⟨p,h',q'⟩; exact ⟨⟨p,by omega⟩,by omega⟩
  have zt : Thin a c r d (duo a c P (a-3) i) := by
    refine ⟨next (next s.row _) _,fun z=>z.1 ?_,?_,fun z p=>by have := sh z p; omega,?_⟩
    · exact ⟨⟨s.tie.mp px,by unfold D; omega⟩,by unfold D; omega⟩
    · have := (s.arc g).weight
      have := bd (a:=a) (by omega) px c
      have := bd (a:=a) (by omega) v c
      unfold duo; omega
    intro y l _
    refine ⟨j,by omega,⟨⟨s.core j (by omega),by unfold D; omega⟩,by unfold D; omega⟩,?_⟩
    intro z k p; have := (bounds z k (sh z p)).mp p; unfold D; omega
  refine ⟨v,(peel g zt).mpr ⟨?_,?_⟩⟩
  · rw [Gap.intervalPop P _ (by omega) (by omega) bounds,offsetPop]
    exact m
  rw [pop0 (by intro z l _ p; have := sh z p; omega)]

def absent (a : Nat) (P : Board) := ¬T a P (a-3) ∧ ∀ z, 2*a≤z → ¬P z

theorem answerX (g : Frame a c r d) (hc : 6≤c) (s : YField a c r d P) (px : P (a-3))
    (v : safe a c r P) (w : ¬absent a P) : ¬Loss a c (triple a) (cut a c P (a-3)) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  intro win
  have hit (i) (l : c-4≤i) (u : i≤c-1) (m : left a P i%2=0) : False :=
    (recursion.mp win).2 ⟨i,xReply g s px (j:=0) (.inr ⟨by omega,l,u,rfl,rfl,rfl⟩) m⟩
  have anchor (p : T a P (c-2)) : False := by
    by_cases e : left a P (c-2)%2=0
    · exact hit (c-2) (by omega) (by omega) e
    apply hit (c-1) (by omega) (by omega)
    unfold left at *
    rw [show c-1=c-2+1 by omega,pop,ite_eq_left (Nat.zero_le _),bit1 p]; omega
  by_cases q : T a P (a-3)
  · rcases v with n|e|l|p
    · exact n q
    · apply (recursion.mp win).2
      refine ⟨0,xReply g s px (j:=c-1) (.inl ⟨rfl,rfl,rfl,rfl⟩) ?_⟩
      have := Gap.add (T a P) (show r≤a-3 by omega) (show a-3≤a by omega)
      have := popSingle (Nat.le_refl _) (show a-3<a by omega) q
        (by intro i l u p; have := s.lid i u p; omega)
      unfold high at e; unfold bs; omega
    · exact hit _ (by omega) (by omega) l
    exact anchor p
  exact w ⟨q,fun y l p=>anchor (s.anchor g y l p (by omega) (by omega)).1⟩

end
end EvenH
