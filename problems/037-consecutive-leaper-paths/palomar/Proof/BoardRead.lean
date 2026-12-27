module

public import Proof.GemRoute
public import Proof.Connect

@[expose] public section
namespace Thin.Gem
open ThinWrap

variable {r : Nat} {P : Trace V}

def toPoint (p : V) : Point := (p.1.toNat,p.2.toNat)

theorem portray (g : Route r P) : ∃ Q : Trace Point, Q.n=P.n ∧
    Trail r (3*r+1) Q ∧ (hop r P.last P.first → Loop r (3*r+1) Q) ∧
    ∀ i, Q.f i=toPoint (P.f i) := by
  have good {x y : V} (a : P.Has x) (b : P.Has y) (e : hop r x y) :
      Jump r (toPoint x) (toPoint y) := by
    have w := g.1 a
    have v := g.1 b
    unfold within at w v
    unfold hop gap at e
    simp only [Jump,Direct,toPoint]
    omega
  have inj ⦃x y : V⦄ (a : P.Has x) (b : P.Has y) (e : toPoint x = toPoint y) : x=y := by
    have w := g.1 a
    have v := g.1 b
    unfold within at w v
    simp only [toPoint,Prod.mk.injEq] at e
    apply Prod.ext <;> omega
  let Q := P.map toPoint inj
  have inside : ∀ ⦃x⦄, Q.Has x → OnBoard r (3*r+1) x := by
    intro x v
    obtain ⟨y,b,rfl⟩ := Trace.map_has.mp v
    have u := g.1 b
    unfold within at u
    simp only [toPoint,OnBoard]
    omega
  have path : Trail r (3*r+1) Q := by
    refine ⟨inside,?_⟩
    rintro x y ⟨i,j,a,b,u,rfl,rfl⟩
    exact good (x:=P.f i) (y:=P.f j) ⟨i,a,rfl⟩ ⟨j,b,rfl⟩ (g.2 ⟨i,j,a,b,u,rfl,rfl⟩)
  refine ⟨Q,rfl,path,fun h => ⟨inside,?_⟩,fun _ => rfl⟩
  intro x y v
  have endJump : Jump r Q.last Q.first := good P.end_mem P.begin_mem h
  rcases v.split with a|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact path.2 a
  · exact jump_symm endJump
  exact endJump

end Thin.Gem
