module

public import Proof.FourRows

@[expose] public section

namespace Thin.Plus
open Site

/-- A reflection in a strip with an odd number of columns preserves
    the parity of every column. -/
def turn (r : Nat) : Site → Site
  | mark i x => mark i (4*r+2-x)
  | aux k x => aux k (4*r+2-x)

variable {a r h : Nat} {u v : Site} {A : Trace Site}

theorem turn_back (m : Fits a 0 (4*r+3) h u) : turn r (turn r u) = u := by
  cases u <;> simp [Fits,turn] at m ⊢ <;> omega

theorem valid (x : Fits a 0 (4*r+3) h u) (y : Fits a 0 (4*r+3) h v)
    (d : Near r u v) : Near r (turn r u) (turn r v) := by
  cases u <;> cases v <;> simp only [Fits,turn,Near,Reach] at x y d ⊢ <;> omega

theorem turned (F : Strip r a 0 (4*r+3) h A) :
    ∃ B : Trace Site, Strip r a 0 (4*r+3) h B ∧
      ∀ ⦃u v⦄, A.Edge u v → B.Edge (turn r u) (turn r v) := by
  have inj : ∀ ⦃u v⦄, A.Has u → A.Has v → turn r u = turn r v → u = v := by
    intro u v hu hv e
    exact (turn_back (F.inside hu)).symm.trans
      ((congrArg (turn r) e).trans (turn_back (F.inside hv)))
  refine ⟨A.map _ inj,⟨?_,?_,?_⟩,fun _ _ e => Trace.map_edge e⟩
  · intro u t
    obtain ⟨z,hz,rfl⟩ := Trace.map_has.1 t
    have q := F.inside hz
    cases z <;> simp only [Fits,turn] at q ⊢ <;> omega
  · intro i z hi _ g p
    apply Trace.map_has.2
    exact ⟨mark i (4*r+2-z),F.covers _ _ hi (Nat.zero_le _) (by omega) (by omega),
      congrArg (mark i) (show 4*r+2-(4*r+2-z)=z by omega)⟩
  rintro _ _ ⟨i,j,hi,hj,d,rfl,rfl⟩
  have e : A.Edge (A.f i) (A.f j) := ⟨i,j,hi,hj,d,rfl,rfl⟩
  exact valid (F.inside e.left) (F.inside e.right) (F.legal e)

end Thin.Plus
