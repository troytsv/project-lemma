module

public import Lemma040.SLFirst

@[expose] public section

namespace Capacity16.Pencil7
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000

private theorem ok0 : Valid (forward 0) (backward 0) ∧ Part 0 0 ∧ Part 0 1 ∧ Part 0 2 :=
  ⟨valid0, part00, by decide +kernel, by decide +kernel⟩

private theorem ok1 : Valid (forward 1) (backward 1) ∧ Part 1 0 ∧ Part 1 1 ∧ Part 1 2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ok2 : Valid (forward 2) (backward 2) ∧ Part 2 0 ∧ Part 2 1 ∧ Part 2 2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ok3 : Valid (forward 3) (backward 3) ∧ Part 3 0 ∧ Part 3 1 ∧ Part 3 2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ok4 : Valid (forward 4) (backward 4) ∧ Part 4 0 ∧ Part 4 1 ∧ Part 4 2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem components {d : Nat} (hd : d < 5) :
    Valid (forward d) (backward d) ∧ Part d 0 ∧ Part d 1 ∧ Part d 2 := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4

theorem send_union (f : Nat → Nat) (A B : Family) :
    send f (A ∪ B) = send f A ∪ send f B :=
  image_union _ _

theorem send_comp (e f : Equiv.Perm Nat) (A : Family) :
    send (e.trans f) A = send f (send e A) := by
  unfold send
  rw [image_image]
  apply image_congr
  intro S _
  change S.image (e.trans f) = (S.image e).image f
  rw [image_image]
  rfl

theorem Motion.trans {e f : Equiv.Perm Nat} (he : Motion e) (hf : Motion f) :
    Motion (e.trans f) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact (congrArg f (he.1 i hi)).trans (hf.1 i hi)
  · rw [send_comp,he.2.1,hf.2.1]
  · rw [send_comp,he.2.2,hf.2.2]

theorem Motion.refl : Motion (Equiv.refl Nat) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩ <;> simp [send]

end Capacity16.Pencil7
