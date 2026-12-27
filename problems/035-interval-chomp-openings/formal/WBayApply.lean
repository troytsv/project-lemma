import WBaySandwich
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

variable {w : List Tile} {e : Gate}
def marked (a p : Nat) (P : Pos) :=
    EvenCut.earlier a (p+4) P ∨ ∃ x, x<p ∧
      Loss a (p+4) (EvenCut.earlier a (p+4)) (cut a (p+4) P x)

theorem ClosedTests.correct (t : ClosedTests a p n g w e) (s : Whole a p n g P)
    (d : ∀ Q, Whole a p n g Q → (accepts w 2 Q ↔ marked a p Q)) :
    accepts w 3 P ↔ Loss a (p+4) (EvenCut.earlier a (p+4)) P := by
  induction u : count P (4*a) using Nat.strongRecOn generalizing P with
  | ind j ih =>
    have h := t.size
    have := h.low;have := h.left;have := h.right
    rw [t.genuine s,d P s,marked,or_assoc,not_or,recursion]
    refine and_congr_right fun _=>not_congr ?_
    have step (x : Nat) (v : arena a p n g x) (k : P x) :
        accepts w 3 (cut a (p+4) P x) ↔
        Loss a (p+4) (EvenCut.earlier a (p+4)) (cut a (p+4) P x) := by
      have b := dropSize a (p+4) k (4*a) (by unfold arena at v;omega)
      exact ih _ (u ▸ b) (s.step h v) rfl
    constructor
    · rintro (⟨x,m,b⟩|⟨x,v,k,b⟩)
      · exact ⟨_,s.all _ m,b⟩
      exact ⟨x,k,(step x v k).mp b⟩
    rintro ⟨x,k,b⟩
    rcases s.inside _ k with m|v
    · exact .inl ⟨x,m,b⟩
    exact .inr ⟨x,v,k,(step x v k).mpr b⟩

theorem collect (s : Size a p n g) (h : Canvas a p n g w)
    {q : Page} (wire : Wired q w) (u : reaches q ⟨2,3,3,3,3⟩)
    (z : Bounds e w) (k : resident e ⟨3,3,false,false,false⟩) :
    ClosedTests a p n g w e := by
  have := s.left
  refine ⟨s,h,z,k,?_⟩
  intro P
  rw [Wide.test wire u (D:=small a p n)
      (by intro x;exact ⟨.inl rfl,by unfold row;omega⟩) h.order]
  simp only [h.full]
#print axioms ClosedTests.correct

end
end Current.Wide.Bay

