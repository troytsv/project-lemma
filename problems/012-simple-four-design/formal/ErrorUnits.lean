import CyclicIncidence

namespace Design13.Cyclic

def units (rs : List Nat) (u : Nat → Nat) : List Nat :=
  rs.flatMap (fun r => List.replicate (u r) r)
def up (c : Nat → Nat) (r : Nat) := c r - 6
def down (c : Nat → Nat) (r : Nat) := 6 - c r
def error (rs : List Nat) (c : Nat → Nat) : Nat :=
  total rs (fun r => (up c r + down c r)^2)

theorem copies_weight (rs : List Nat) (u w : Nat → Nat) :
    total (units rs u) w = total rs (fun r => u r * w r) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [units, List.flatMap_cons, total, List.map_append, List.map_replicate,
      List.sum_append_nat, List.sum_replicate_nat, List.map_cons, List.sum_cons] at *
    rw [ih]

theorem total_one (rs : List Nat) : total rs (fun _ => 1) = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [total_cons, ih, Nat.add_comm]

theorem total_six (rs : List Nat) : total rs (fun _ => 6) = 6 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [total_cons, ih, List.length_cons]; omega

theorem unit_member {r : Nat} {rs : List Nat} {u : Nat → Nat} (h : r ∈ units rs u) :
    r ∈ rs ∧ 0 < u r := by
  obtain ⟨q,hq,hrep⟩ := List.mem_flatMap.mp h
  obtain ⟨hn,heq⟩ := List.mem_replicate.mp hrep
  subst r
  exact ⟨hq, by omega⟩

theorem units_disjoint (rs : List Nat) (c : Nat → Nat) :
    ∀ r ∈ units rs (up c), r ∉ units rs (down c) := by
  intro r hp hn
  have h1 := (unit_member hp).2
  have h2 := (unit_member hn).2
  simp only [up, down] at h1 h2
  omega

theorem unit_balance (rs : List Nat) (c w : Nat → Nat) :
    total (units rs (up c)) w + total rs (fun r => 6 * w r) =
    total (units rs (down c)) w + total rs (fun r => c r * w r) := by
  rw [copies_weight, copies_weight, ← total_add, ← total_add]
  apply total_congr
  intro r _
  rw [← Nat.add_mul, ← Nat.add_mul]
  have h : up c r + 6 = down c r + c r := by unfold up down; omega
  rw [h]

theorem unit_lengths (rs : List Nat) (c : Nat → Nat)
    (h : total rs c = 6 * rs.length) :
    (units rs (up c)).length = (units rs (down c)).length := by
  have hs := unit_balance rs c (fun _ => 1)
  simp only [total_one, Nat.mul_one, total_six, h] at hs
  omega

theorem unit_len (rs : List Nat) (u : Nat → Nat) :
    (units rs u).length = total rs u := by
  have h := copies_weight rs u (fun _ => 1)
  simpa only [total_one, Nat.mul_one] using h

theorem small_units (rs : List Nat) (c : Nat → Nat) :
    (units rs (up c)).length + (units rs (down c)).length ≤ error rs c := by
  rw [unit_len, unit_len, ← total_add]
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    have bound : up c r + down c r ≤ (up c r + down c r)^2 := by
      simpa only [Nat.pow_two] using Nat.le_mul_self (up c r + down c r)
    exact Nat.add_le_add bound ih

theorem no_units (rs : List Nat) (c : Nat → Nat)
    (h : (units rs (up c)).length + (units rs (down c)).length = 0) : error rs c = 0 := by
  rw [unit_len, unit_len] at h
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [total_cons] at h
    have hx : up c r + down c r = 0 := by omega
    have ht := ih (by omega)
    change (up c r + down c r)^2 + error rs c = 0
    simp [hx, ht]
end Design13.Cyclic
