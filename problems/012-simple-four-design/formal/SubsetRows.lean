import SingleCycle

namespace Design13

def weight13 (x : Nat) : Nat := ((List.range 13).filter x.testBit).length

/-- Every generated six-subset extends the row, appears once, and lies in range. -/
def goodRow (q : Nat) : Bool :=
  if weight13 q = 4 then
    let xs := completions q
    xs.length == 36 && decide xs.Nodup &&
      xs.all (fun m => m < 8192 && weight13 m == 6 && (m &&& q) == q)
  else true

def rowChunk (k : Nat) : Bool := (List.range 64).all fun i => goodRow (64*k+i)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem all_chunks : ∀ k : Fin 128, rowChunk k.val = true := by decide +kernel

theorem good_physical_row (q : Nat) (hq : q < 8192) : goodRow q = true := by
  have h := List.all_eq_true.mp (all_chunks ⟨q / 64, by omega⟩) (q % 64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa [Nat.div_add_mod] using h

end Design13
