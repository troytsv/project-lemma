import WBayStretch
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

variable {w : List Tile} {e : Gate}

structure ClosedTests (a p n g : Nat) (w : List Tile) (e : Gate) : Prop where
  size : Size a p n g
  shape : Canvas a p n g w
  proof : Bounds e w
  front : resident e ⟨3,3,false,false,false⟩
  law : ∀ P, accepts w 3 P ↔ ¬(accepts w 2 P ∨
        ∃ x, arena a p n g x ∧ P x ∧ accepts w 3 (take (small a p n) P x))

theorem ClosedTests.quiet (t : ClosedTests a p n g w e) (s : Whole a p n g P)
    (u : arena a p n g x) (r : row p n x) (h : ¬Q x) (q : accepts w 3 Q)
    (le : ∀ y, Q y → P y) : ∀ y, Q y → y<2*a := by
  intro y v
  have := t.size.left
  rcases s.inside _ (le _ v) with l|b
  · omega
  apply Nat.lt_of_not_ge
  intro z
  exact t.shape.quiet t.proof t.front q u r h y b z v

theorem ClosedTests.shorter (t : ClosedTests a p n g w e) (s : Whole a p n g P)
    (u : arena a p n g x) (q : accepts w 3 (take (small a p n) P x)) :
    cut a (p+4) P x=take (small a p n) P x := by
  have := t.size.left
  have h : ¬take (small a p n) P x x :=
    fun y=>y.2 ⟨.inl rfl,by unfold row;omega⟩
  funext y
  apply propext
  constructor
  · exact fun m=>⟨m.1,fun d=>m.2 d.1⟩
  intro v
  exact ⟨v.1,fun d=>v.2 ⟨d,fun r l=>False.elim (Nat.not_le.mpr
    (t.quiet s u r h q (fun _ k=>k.1) y v) l)⟩⟩

theorem ClosedTests.longer (t : ClosedTests a p n g w e) (s : Whole a p n g P)
    (u : arena a p n g x) (r : row p n x)
    (q : accepts w 3 (cut a (p+4) P x)) :
    cut a (p+4) P x=erase a p n P x := by
  have k := t.quiet s u r (fun t=>t.2 (.inl rfl)) q (fun _ v=>v.1)
  funext y
  apply propext
  exact ⟨fun m=>⟨⟨m.1,fun d=>m.2 d.1⟩,k _ m⟩,fun m=>⟨m.1.1,fun d=>
    m.1.2 ⟨d,fun _ h=>False.elim (Nat.not_le.mpr m.2 h)⟩⟩⟩

theorem ClosedTests.genuine (t : ClosedTests a p n g w e) (s : Whole a p n g P) :
    accepts w 3 P ↔ ¬(accepts w 2 P ∨
        ∃ x, arena a p n g x ∧ P x ∧ accepts w 3 (cut a (p+4) P x)) := by
  constructor
  · intro h
    have b := (t.law P).mp h
    rintro (m|⟨x,u,k,q⟩)
    · exact b (.inl m)
    by_cases r : row p n x
    · rw [t.longer s u r q] at q
      exact t.shape.long t.size t.proof t.front h u r k q
    have y : cut a (p+4) P x=take (small a p n) P x := by
      funext z;simp [small,take,cut,r]
    rw [y] at q
    exact b (.inr ⟨_,u,k,q⟩)
  intro h
  apply (t.law P).mpr
  rintro (m|⟨x,u,k,q⟩)
  · exact h (.inl m)
  exact h (.inr ⟨x,u,k,by rw [t.shorter s u q];exact q⟩)
#print axioms ClosedTests.genuine
end
end Current.Wide.Bay

