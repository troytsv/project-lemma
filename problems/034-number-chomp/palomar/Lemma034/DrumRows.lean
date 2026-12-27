module

public import Lemma034.WarpData

@[expose] public section

namespace Chomp.Loom.Drum

variable {Z : Chain.Net}

def vertexIds (Z : Chain.Net) : List Nat := List.range (Z.n + 1)

theorem mem_vertexIds {i : Nat} : i ∈ vertexIds Z ↔ i ≤ Z.n := by
  rw [vertexIds, List.mem_range]
  omega

def choices : List Bool := [false, true]

@[simp] private theorem mem_choices (b : Bool) : b ∈ choices := by
  cases b <;> simp [choices]

def enumerateBlocks (D : Grid Z) : List Block :=
  choices.flatMap fun b =>
    (List.range 5).flatMap fun d =>
      (List.range D.copies).map fun i => ⟨b, d, i⟩

theorem mem_blocks {D : Grid Z} {h : Block} :
    h ∈ enumerateBlocks D ↔ D.okay h := by
  constructor
  · intro member
    obtain ⟨b, _, byWidth⟩ := List.mem_flatMap.mp member
    obtain ⟨d, hd, byCopy⟩ := List.mem_flatMap.mp byWidth
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp byCopy
    exact ⟨List.mem_range.mp hd, List.mem_range.mp hi⟩
  · intro valid
    exact List.mem_flatMap.mpr ⟨h.b, mem_choices _, List.mem_flatMap.mpr
      ⟨h.d, List.mem_range.mpr valid.1, List.mem_map.mpr
        ⟨h.i, List.mem_range.mpr valid.2, rfl⟩⟩⟩

def enumerateRows (D : Grid Z) : List Row :=
  (vertexIds Z).map Row.act ++
    (if Z.n % 2 = 0 then [Row.pad] else []) ++
    ((List.range 19).flatMap fun j => choices.map (Row.port j)) ++
    ((enumerateBlocks D).flatMap fun h =>
      choices.flatMap fun s => choices.map (Row.strip h s))

theorem mem_rows {D : Grid Z} {r : Row} :
    r ∈ enumerateRows D ↔ D.valid r := by
  cases r <;> by_cases even : Z.n % 2 = 0 <;>
    simp [enumerateRows, even, List.mem_flatMap, mem_vertexIds, mem_blocks, Grid.valid]

end Chomp.Loom.Drum
