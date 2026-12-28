module

public import Lemma040.EightTrace
public import Lemma040.EightMove
public import Lemma040.EightSelect
public import Lemma040.EightBoard

@[expose] public section

namespace Eight
set_option autoImplicit false

/-- Only the statement for a position crosses a batch boundary. -/
def Excluded (s : Pos) : Prop :=
  (∀ x ∈ s.paid, 4 ≤ Column.count x) ∧ Refuted s
def Safe (B : List Pos) : Prop := ∀ s ∈ B, Excluded s

theorem advance {B : List Pos} {s : Pos} (st : Step B s) (prev : Safe B) :
    Excluded s := by
  obtain ⟨f,ok,links⟩ := st
  refine ⟨positive_of_shape ok,?_⟩
  intro a h
  obtain ⟨x,need,select⟩ := force ok h
  obtain ⟨small,t,ht,p,toT⟩ := links x need
  obtain ⟨proper,excluded⟩ := prev t ht
  obtain ⟨b,seen⟩ := move h (select small) toT proper
  exact excluded b seen

theorem chain {B T : List Pos} (st : Linked B T) (prev : Safe B) : Safe T := by
  induction T generalizing B with
  | nil => intro s hs; contradiction
  | cons s T ih =>
    obtain ⟨a,b⟩ := st
    have now := advance a prev
    have nb : Safe (s :: B) := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · exact now
      · exact prev t h
    intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact now
    · exact ih b nb t h

theorem empty_safe : Safe [] := by intro s hs; contradiction

theorem join {A B : List Pos} (a : Safe A) (b : Safe B) : Safe (A ++ B) := by
  intro s h
  exact (List.mem_append.mp h).elim (a s) (b s)

/-- The missing full result would require a checked chain reaching the empty star.
A conditional route or a chain ending at some other record is insufficient. -/
theorem board_exclusion {A : List Pos} (valid : Safe A) (root : start ∈ A) :
    ∀ B : Capacity16.Board 27, ¬ Capacity16.Cover 8 B := by
  intro B h
  obtain ⟨a,init⟩ := board_start B h
  exact (valid start root).2 a init

theorem full_rule {A B : List Pos} (first : Linked [] A) (second : Linked A B)
    (root : start ∈ A ++ B) : ∀ P : Capacity16.Board 27, ¬ Capacity16.Cover 8 P := by
  have a := chain first empty_safe
  exact board_exclusion (join a (chain second a)) root

end Eight
