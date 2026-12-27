import WBayMap
import DMarkTruth
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

open Lens

variable {w : List Tile}

structure Canvas (a p n g : Nat) (w : List Tile) : Prop where
  full : ∀ x, active w x ↔ arena a p n g x
  order : List.Pairwise (connected (small a p n)) w
  kind : ∀ t∈w, t.d.site=true → (middle t.d=true ↔ row p n t.x) ∧ (high t.d=true ↔ 2*a≤t.x)
  recoil : ∀ t∈w, t.d.site=false → high t.d=false ∧ t.d.ahead 4=false

theorem canvas (s : Size a p n g) (m : Layout a p n g u 0 l) (h : Printed w l) :
    Canvas a p n g w := by
  refine ⟨?_,inOrder h (m.order s),?_,?_⟩
  · intro x
    rw [m.full s]
    constructor
    · rintro ⟨v,f,t,j⟩
      obtain ⟨i,g,_,k⟩ := found h f t
      exact ⟨i,g,j.trans k⟩
    rintro ⟨i,e,rfl⟩;exact placed h e
  · intro t f d
    obtain ⟨i,g,b,c⟩ := found h f d
    obtain ⟨_,y,_⟩ := m.entry g
    rw [b,c];exact y.classes s
  intro t _ r
  have z : high t.d=false := by
    simp only [high,decide_eq_false_iff_not]
    rintro (q|q|q) <;> rw [q] at r <;> contradiction
  simp [z,Role.ahead,r]

theorem Canvas.down (j : Canvas a p n g w) (t : Whole a p n g P) :
    Watch.down (small a p n) w P :=
  fun _ y b _ u d=>t.closed _ y ((j.full _).mp b) u d.1

theorem Canvas.quiet (j : Canvas a p n g w) {e : Gate} (d : Bounds e w)
    (b : resident e ⟨3,3,false,false,false⟩) (s : accepts w 3 P)
    (u : arena a p n g x) (r : row p n x) (h : ¬P x) (y : Nat) (v : arena a p n g y)
    (t : 2*a≤y) : ¬P y := by
  obtain ⟨i,f,g,rfl⟩ := (j.full _).mpr u
  obtain ⟨m,l,k,rfl⟩ := (j.full _).mpr v
  intro z
  exact (d.guards b s).1 ⟨i,f,(j.kind i f g).1.mpr r,by simp [feed,g,h]⟩
    ⟨m,l,(j.kind m l k).2.mpr t,by simp [feed,k,z]⟩

end
end Current.Wide.Bay

