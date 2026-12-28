module

public import Lemma040.EightTrace

@[expose] public section

/-!
The rules through `project` are from the accepted 27/8 pilot,
`eightpilot/EightFrontier.lean`. They need no sample data. Each batch can
use just the proved positions it needs, in the order required by its links.
-/
namespace Eight
set_option autoImplicit false

def ClosedUnder (P : Pos → Prop) : Prop :=
  ∀ {B : List Pos} {s : Pos}, Step B s → (∀ t ∈ B, P t) → P s

def Proved (s : Pos) : Prop := ∀ P : Pos → Prop, ClosedUnder P → P s

def Frontier (B : List Pos) : Prop := ∀ t ∈ B, Proved t

theorem single_step {B : List Pos} {s : Pos} (route : Step B s)
    (prev : Frontier B) : Proved s := by
  intro P rule
  exact rule route (fun t ht => prev t ht P rule)

theorem extend {B T : List Pos} (prior : Frontier B) (next : Linked B T) :
    Frontier T := by
  induction T generalizing B with
  | nil => intro t h; contradiction
  | cons s T ih =>
    obtain ⟨one,rest⟩ := next
    have now := single_step one prior
    have step : Frontier (s :: B) := by
      intro t h
      rcases List.mem_cons.mp h with rfl|ht
      · exact now
      · exact prior t ht
    intro t h
    rcases List.mem_cons.mp h with rfl|ht
    · exact now
    · exact ih step rest t ht

theorem combine {A B : List Pos} (a : Frontier A) (b : Frontier B) :
    Frontier (A ++ B) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (a t) (b t)

theorem project {A B : List Pos} (a : Frontier A) (subset : B ⊆ A) :
    Frontier B := fun t ht => a t (subset ht)

theorem noItems : Frontier [] := by
  intro s h
  contradiction

theorem put {s : Pos} {L : List Pos} (h : Proved s) (t : Frontier L) :
    Frontier (s :: L) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|ht
  · exact h
  · exact t y ht

theorem fetch {L : List Pos} (F : Frontier L) (i : Nat) {s : Pos}
    (eq : L[i]? = some s) : Proved s :=
  F s (List.mem_of_getElem? eq)

end Eight
