import WBayExtra
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

variable {w : List Tile} {f : Feed} {p : Gate} {d : Tile} {s : Token}

theorem Bounds.ok (v : Bounds p w) (g : fits f) (r : resident p s) : safe s w f := by
  induction v generalizing s with
  | stop h =>
    rcases r with e|⟨b,t⟩|⟨i,u,rfl⟩
    · simp [safe,e,run]
    · simp [safe,b,t,run]
    exact safeEnd h u
  | @next p l r t w b m tr ih =>
    rcases r with e|⟨h,q⟩|⟨i,u,rfl⟩
    · rw [safe,e,run,(b (f t)).1,(tr _ (g t)).zero g]
      intro;contradiction
    · intro _
      rw [ite_eq_left h,q,run,(b (boil f t)).1,(tr _ (g t)).zero (boilFit g)]
      decide
    have a:=m i (Nat.zero_le _) u
    apply safeStep (ih _ (g t) (a.1 (f t)))
    intro h j k
    have ff : offered t true := by rw [←k];exact g t
    exact ih true ff (a.2 h j)

theorem Bounds.guards (v : Bounds p w) (r : resident p ⟨3,3,false,false,false⟩)
    (h : accepts w 3 P) :
    (missing (feed P) w → ¬ extra (feed P) w) ∧ ¬forced (feed P) w 3 := by
  have x := v.ok (feedGood P) r h
  simpa using x
#print axioms Bounds.guards
end
end Current.Wide.Bay

