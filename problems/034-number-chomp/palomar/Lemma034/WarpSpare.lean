module

public import Lemma034.WarpStep

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
open Marks4 Sparse
variable {h' : Block} {ε : Bool}
namespace Script
def addOn (S : Script D) (h : Block) (y : Nat) := S.W y ∨ y=S.missing h

theorem addOn.sparse (w : S.addOn h y) (o : D.okay h) : S.spare y := by
  rcases w with a|rfl
  · exact spareW a
  exact .inr ⟨h,_,o,S.pointCell o false,S.missingVal o⟩

theorem bonusHop (o : D.okay h') (a : S.E x) (b : S.E y) (w : S.Hop h x y)
    (u : S.seed h'=x+i) (v : S.seed h'=y+j) : S.Hop h i j := by
  unfold Hop at w ⊢
  rw [correct (bonus o a u _) (by decide),correct (bonus o b v _) (by decide)]
  have eq : S.slide h (.fresh h')=0 := rfl
  omega

theorem sumHop (a : S.E x) (b : S.E y) (u : S.E i) (v : S.E j)
    (w : S.Hop h x y) (t : S.Hop h i j) :
    S.Hop h (x+i) (y+j) := by
  unfold Hop at w t ⊢
  rw [addRead a u,addRead b v]
  omega

theorem holdMiss (w : S.Hop h x y) (m : ¬S.T x) : ¬S.T y := by
  rintro ⟨i,u,e⟩
  have z : S.read (S.slide h) y=0 := by
    rw [e,S.highRead u];rfl
  apply m
  exact ⟨i,u,(show x=y by have := w.2;omega).trans e⟩

theorem elsewhere (o : D.okay h') (p : h'≠h) (w : S.Hop h x y)
    (a : x≠S.point h' false) : y≠S.point h' false := by
  intro eq
  have z : S.read (S.slide h) y=0 := by
    rw [eq,S.pointRead o];simp [slide,p]
  have := w.2
  exact a (by omega)

theorem switchSpare (h : Block) (p : S.spare i) :
    ∃ j, S.spare j ∧ S.Hop h i j := by
  rcases p with ⟨m,x,y,b,c,rfl⟩|⟨u,x,o,a,e⟩
  · obtain ⟨z,t,g⟩ := switchRow h b
    obtain ⟨v,r,q⟩ := switchRow h c
    have l := sumHop b t c r g q
    exact ⟨_,.inl ⟨holdMiss l m,_,_,t,r,rfl⟩,l⟩
  obtain ⟨y,b,w⟩ := switchRow h a
  have v := rowBound b
  have z := S.seedBound o
  have r : S.seed u=y+(S.seed u-y) := by omega
  exact ⟨_,.inr ⟨u,y,o,b,r⟩,bonusHop o a b w e r⟩

theorem freshHop (p : D.okay h') (a : S.E x) (e : S.seed h'=x+i)
    (g : h'=h ∨ x≠S.point h' false) : ∃ j, S.addOn h j ∧ S.Hop h i j := by
  obtain ⟨y,b,w⟩ := switchRow h a
  have v := rowBound b
  have z := S.seedBound p
  have r : S.seed h'=y+(S.seed h'-y) := by omega
  refine ⟨_,?_,bonusHop p a b w e r⟩
  by_cases n : y=S.point h' false
  · have l : h'=h := Classical.byContradiction fun neq =>
      elsewhere p neq w (g.resolve_left neq) n
    subst h';rw [n];exact .inr rfl
  exact .inl (.inr ⟨h',p,y,b,n,r⟩)

theorem switchAdd (o : D.okay h) (p : S.addOn h i) :
    ∃ j, S.addOn h j ∧ S.Hop h i j := by
  rcases p with (⟨m,x,y,b,c,rfl⟩|⟨u,k,x,a,d,e⟩)|rfl
  · obtain ⟨z,t,g⟩ := switchRow h b
    obtain ⟨v,r,q⟩ := switchRow h c
    have l := sumHop b t c r g q
    exact ⟨_,.inl (.inl ⟨holdMiss l m,_,_,t,r,rfl⟩),l⟩
  · exact freshHop k a e (.inr d)
  exact freshHop o (S.pointCell o false) (S.missingVal o) (.inl rfl)

end Script
end Chomp.Loom
