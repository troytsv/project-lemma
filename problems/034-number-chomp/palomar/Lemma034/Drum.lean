module

public import Lemma034.DrumBits

@[expose] public section

namespace Chomp.Loom.Drum

variable {Z : Chain.Net} {D : Grid Z}

def enumerateCells (switch : Switches D) : List Cell :=
  (enumerateRows D).map Cell.raw ++
    ((enumerateRows D).flatMap fun r =>
      ((List.range D.length).filter (bitTest switch r)).map (Cell.comp r)) ++
    (((List.range D.length).filter (markedTest switch)).map Cell.dot)

theorem mem_cells (switch : Switches D) {c : Cell} :
    c ∈ enumerateCells switch ↔ D.good c := by
  cases c with
  | raw r => simp [enumerateCells, List.mem_flatMap, mem_rows, Grid.good]
  | comp r t =>
    simp [enumerateCells, List.mem_flatMap, mem_rows, Grid.good, and_assoc]
    constructor
    · rintro ⟨_, valid, _, bound, test, rfl, rfl⟩
      exact ⟨valid, bound, (bit_correct switch valid _).mp test⟩
    · rintro ⟨valid, bound, bit⟩
      exact ⟨r, valid, t, bound, (bit_correct switch valid t).mpr bit, rfl, rfl⟩
  | dot t => simp [enumerateCells, List.mem_flatMap, marked_correct, Grid.good]

def register (switch : Switches D) : Register D where
  blocks := enumerateBlocks D
  cells := enumerateCells switch
  hasBlock _ := mem_blocks
  hasCell _ := mem_cells switch

end Chomp.Loom.Drum
