module

public import Proof.RegularNet

@[expose] public section

namespace Thin.Fold

variable {r m a k i j : Int} {s : State} {D : Design r m a} {P : Dot → Prop}

structure Stable (D : Design r m a) (s : State) (P : Dot → Prop) : Prop where
  pins : Holds (D.network s) P
  new : ∀ t u v, Switch (D.network s) (D.network t) u v → (P u ↔ P v)

namespace Design
variable (D)

theorem trade (h : D.freeTurn k j) (s : State) :
    D.dest (change s k j) k (j-1) = D.dest s k j ∧
    D.dest (change s k j) k j = D.dest s k (j-1) := by
  have none (t : State) (off : ¬D.onAt t k j) :
      D.dest t k (j-1)=j-1 ∧ D.dest t k j=j := by
    have active : D.onAt (change t k j) k j := (D.toggle h).mpr off
    have a : ¬D.onAt t k (j-1) := fun y =>
      D.spread ((D.elsewhere (s:=t) (k:=k) (j:=j)
        (show (k,j-1) ≠ (k,j) by simp [Ne];omega)).mpr y) active (by omega)
    have b : ¬D.onAt t k (j+1) := fun y =>
      D.spread active ((D.elsewhere (s:=t) (k:=k) (j:=j)
        (show (k,j+1) ≠ (k,j) by simp [Ne];omega)).mpr y) rfl
    exact ⟨(D.straight a (by simpa using off)).1,(D.straight off b).1⟩
  by_cases d : D.onAt s k j
  · have z := none (change s k j) (fun a => (D.toggle h).mp a d)
    rw [z.1,z.2,(D.turnR d).1,(D.turnL d).1]; exact ⟨rfl,rfl⟩
  have z := none s d
  have b : D.onAt (change s k j) k j := (D.toggle h).mpr d
  rw [z.1,z.2,(D.turnL b).1,(D.turnR b).1]; exact ⟨rfl,rfl⟩

theorem rewire (h : D.freeTurn k j) (s : State) :
    Switch (D.network s) (D.network (change s k j))
      (k,j-1) (k+1,D.dest s k j) := by
  have u := (D.option h).2.1
  have v := (D.option h).2.2
  apply Switch.add
  refine ⟨_,_,_,D.up u,D.down v,D.up u,?_,?_⟩
  · rw [← (D.trade h s).1]; exact D.down u
  rintro x y ⟨⟨l,i⟩,z,e,rfl⟩ b d
  change (l,D.key s l i)≠(k,D.key s k (j-1)) at b
  change (l,D.key s l i)≠(k,D.key s k j) at d
  have a : (l,i)≠(k,j) := by rintro h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; exact d rfl
  have c : (l,i+1)≠(k,j) := by
    intro h;obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; exact b (by simp)
  refine ⟨(l,i),z,?_,?_⟩
  · change x=(l,i) ∨ x=(l+1,D.dest s l i) at e
    change x=(l,i) ∨ x=(l+1,D.dest (change s k j) l i)
    simpa only [dest,D.elsewhere a,D.elsewhere c] using e
  change (l,D.key s l i)=(l,D.key (change s k j) l i)
  simp only [key,D.elsewhere a,D.elsewhere c]

end Design
namespace Stable

variable (H : Stable D s P)
include H

theorem follow (slot : D.slot k i) : P (k,i) ↔ P (k+1,D.dest s k i) :=
  H.pins.first (D.up slot) (D.down slot)

theorem changeable (h : D.freeTurn k j) : P (k,j-1) ↔ P (k,j) :=
  (H.new _ _ _ (D.rewire h s)).trans (H.follow (D.option h).2.2).symm

theorem first (h : D.onAt s k j) : P (k,j-1) ↔ P (k+1,j) := by
  have e := H.follow (D.enabled h).2.1
  rw [(D.turnL h).1] at e
  exact e

theorem other (h : D.onAt s k j) : P (k,j) ↔ P (k+1,j-1) := by
  have e := H.follow (D.enabled h).2.2
  rw [(D.turnR h).1] at e
  exact e

theorem rise (slot : D.slot k i)
    (left : ¬D.fixedTurn k i) (right : ¬D.fixedTurn k (i+1)) :
    P (k,i) ↔ P (k+1,i) := by
  by_cases a : D.onAt s k i
  · exact (H.changeable ((a.resolve_left left).1)).symm.trans (H.first a)
  by_cases b : D.onAt s k (i+1)
  · have h := (H.changeable ((b.resolve_left right).1)).trans (H.other b)
    simpa using h
  have y := H.follow slot
  rw [(D.straight a b).1] at y
  exact y

end Stable
end Thin.Fold
