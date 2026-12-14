module

public import Design012.SingleCycle

@[expose] public section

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

/-- Parallel bit counts in two-bit, four-bit and eight-bit groups. -/
private def pop (x : Nat) : Nat :=
  let y := x - ((x >>> 1) &&& 0x5555)
  let z := (y &&& 0x3333) + ((y >>> 2) &&& 0x3333)
  let z := (z + (z >>> 4)) &&& 0x0f0f
  (z + (z >>> 8)) &&& 31

/-- A repeated residue rejects a row. Successful rows have distinct masks. -/
private def scan (q : Nat) : List Nat → Nat → Nat → Bool
  | [], _, n => n == 36
  | m :: ms, s, n =>
    m < 8192 && pop m == 6 && (m &&& q) == q && !s.testBit (m % 295) &&
      scan q ms (s ||| 2^(m % 295)) (n+1)

private theorem scan_sound (q : Nat) (ms : List Nat) (s n : Nat) (h : scan q ms s n = true) :
    n + ms.length = 36 ∧ ms.Nodup ∧
    (∀ a ∈ ms, s.testBit (a%295) = false) ∧
    (∀ a ∈ ms, a < 8192 ∧ pop a = 6 ∧ a &&& q = q) := by
  induction ms generalizing s n with
  | nil => simpa [scan] using h
  | cons m ms ih =>
    simp only [scan, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hLen, hxs, hbit, hms⟩ := ih _ _ h.2
    have hmem (a) (ha : a ∈ ms) := hbit a ha
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hmem
    refine ⟨by simp only [List.length_cons]; omega,
      List.nodup_cons.mpr ⟨fun hx => (hmem m hx).2 rfl, hxs⟩, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hv
      · exact h.1.2
      · exact (hmem a hv).1
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hv
      · exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩
      · exact hms a hv

private def quickRow (q : Nat) : Bool :=
  if pop q = 4 then scan q (completions q) 0 0 else true
/-- Each kernel decision covers 256 masks. Separate declarations bound peak replay memory. -/
private def batch (g : Nat) :=
  (List.range 4).all fun j => (List.range 64).all fun i =>
    let x := 64 * (4 * g + j) + i
    (pop x == weight13 x) && quickRow x

private theorem batch_0 : batch 0 = true := by decide +kernel
private theorem batch_1 : batch 1 = true := by decide +kernel
private theorem batch_2 : batch 2 = true := by decide +kernel
private theorem batch_3 : batch 3 = true := by decide +kernel
private theorem batch_4 : batch 4 = true := by decide +kernel
private theorem batch_5 : batch 5 = true := by decide +kernel
private theorem batch_6 : batch 6 = true := by decide +kernel
private theorem batch_7 : batch 7 = true := by decide +kernel
private theorem batch_8 : batch 8 = true := by decide +kernel
private theorem batch_9 : batch 9 = true := by decide +kernel
private theorem batch_10 : batch 10 = true := by decide +kernel
private theorem batch_11 : batch 11 = true := by decide +kernel
private theorem batch_12 : batch 12 = true := by decide +kernel
private theorem batch_13 : batch 13 = true := by decide +kernel
private theorem batch_14 : batch 14 = true := by decide +kernel
private theorem batch_15 : batch 15 = true := by decide +kernel
private theorem batch_16 : batch 16 = true := by decide +kernel
private theorem batch_17 : batch 17 = true := by decide +kernel
private theorem batch_18 : batch 18 = true := by decide +kernel
private theorem batch_19 : batch 19 = true := by decide +kernel
private theorem batch_20 : batch 20 = true := by decide +kernel
private theorem batch_21 : batch 21 = true := by decide +kernel
private theorem batch_22 : batch 22 = true := by decide +kernel
private theorem batch_23 : batch 23 = true := by decide +kernel
private theorem batch_24 : batch 24 = true := by decide +kernel
private theorem batch_25 : batch 25 = true := by decide +kernel
private theorem batch_26 : batch 26 = true := by decide +kernel
private theorem batch_27 : batch 27 = true := by decide +kernel
private theorem batch_28 : batch 28 = true := by decide +kernel
private theorem batch_29 : batch 29 = true := by decide +kernel
private theorem batch_30 : batch 30 = true := by decide +kernel
private theorem batch_31 : batch 31 = true := by decide +kernel

private theorem batch_checked : (g : Nat) → g < 32 → batch g = true
  | 0, _ => batch_0
  | 1, _ => batch_1
  | 2, _ => batch_2
  | 3, _ => batch_3
  | 4, _ => batch_4
  | 5, _ => batch_5
  | 6, _ => batch_6
  | 7, _ => batch_7
  | 8, _ => batch_8
  | 9, _ => batch_9
  | 10, _ => batch_10
  | 11, _ => batch_11
  | 12, _ => batch_12
  | 13, _ => batch_13
  | 14, _ => batch_14
  | 15, _ => batch_15
  | 16, _ => batch_16
  | 17, _ => batch_17
  | 18, _ => batch_18
  | 19, _ => batch_19
  | 20, _ => batch_20
  | 21, _ => batch_21
  | 22, _ => batch_22
  | 23, _ => batch_23
  | 24, _ => batch_24
  | 25, _ => batch_25
  | 26, _ => batch_26
  | 27, _ => batch_27
  | 28, _ => batch_28
  | 29, _ => batch_29
  | 30, _ => batch_30
  | 31, _ => batch_31
  | g + 32, h => by omega


private theorem audited (x : Nat) (hx : x < 8192) :
    pop x = weight13 x ∧ quickRow x = true := by
  let k := x / 64
  have g := batch_checked (k / 4) (by dsimp [k]; omega)
  have j := List.all_eq_true.mp g (k % 4) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have i := List.all_eq_true.mp j (x % 64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa [Nat.div_add_mod, k] using i

theorem all_chunks (k : Fin 128) : rowChunk k.val = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  let q := 64 * k.val + i
  have hq : q < 8192 := by dsimp [q]; omega
  obtain ⟨pq, h⟩ := audited q hq
  change goodRow q = true
  by_cases hw : weight13 q = 4
  · simp only [quickRow, pq, hw, ↓reduceIte] at h
    obtain ⟨hlen, hnodup, _, hms⟩ := scan_sound _ _ _ _ h
    simp only [Nat.zero_add] at hlen
    simp only [goodRow, hw, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨hlen, hnodup⟩, ?_⟩
    intro m hm
    obtain ⟨hl, hp, ha⟩ := hms m hm
    exact ⟨⟨hl, (audited m hl).1 ▸ hp⟩, ha⟩
  · simp [goodRow, hw]


theorem good_physical_row (q : Nat) (hq : q < 8192) : goodRow q = true := by
  have h := List.all_eq_true.mp (all_chunks ⟨q / 64, by omega⟩) (q % 64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa [Nat.div_add_mod] using h

end Design13
