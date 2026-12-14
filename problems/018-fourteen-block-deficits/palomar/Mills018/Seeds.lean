module
public import Mills018.Cover

@[expose] public section
open Finset
namespace Mills018.Seeds

/-- Bits are the incidences on the fourteen indexed blocks. -/
def mask : Fin 17 → ℕ := ![7680,2209,4152,4544,804,2132,1122,1164,9489,658,2314,8777,12295,10400,617,713,2633]

def use (a : Fin 17) (i : Fin 14) : Bool := (mask a).testBit i.val

def step : Fin 17 → ℕ := ![5,3,5,5,5,5,5,5,6,5,5,6,6,3,0,0,0]

def seed : Fin 21 → Fin 17 → ℕ :=
  ![![5,3,5,5,5,5,5,5,6,5,5,6,6,3,0,0,0],
    ![5,2,5,5,5,5,5,5,6,5,5,5,7,4,1,1,0],
    ![4,3,5,5,6,5,6,6,7,6,5,7,6,3,0,0,0],
    ![5,3,6,6,6,5,6,6,7,6,5,7,7,3,0,0,0],
    ![6,3,6,6,6,6,6,6,7,6,6,7,7,4,0,0,0],
    ![6,2,6,6,6,6,6,6,8,6,6,5,8,5,1,1,1],
    ![6,3,6,7,6,6,6,7,8,7,6,8,8,3,0,0,0],
    ![6,3,7,7,7,6,7,7,8,7,6,8,8,4,0,0,0],
    ![7,3,7,7,7,7,7,7,8,7,7,8,8,5,0,0,0],
    ![7,3,7,7,7,7,7,7,9,7,7,7,9,5,1,1,0],
    ![7,1,7,7,7,7,7,7,10,7,7,4,10,7,2,2,2],
    ![7,3,8,8,8,7,8,8,9,8,7,9,9,5,0,0,0],
    ![8,3,8,8,8,8,8,8,9,8,8,9,9,6,0,0,0],
    ![8,5,8,8,8,8,8,8,10,8,8,10,9,5,0,0,0],
    ![8,1,8,8,8,8,8,8,11,8,8,5,11,8,2,2,2],
    ![8,3,9,9,9,8,9,9,10,9,8,10,10,6,0,0,0],
    ![9,3,9,9,9,9,9,9,10,9,9,10,10,7,0,0,0],
    ![9,5,9,9,9,9,9,9,11,9,9,11,11,5,0,0,0],
    ![9,4,9,9,9,9,9,9,11,9,9,9,12,7,1,1,1],
    ![9,3,10,10,10,9,10,10,11,10,9,11,11,7,0,0,0],
    ![9,6,9,9,10,10,10,10,12,10,10,12,11,6,0,0,0]]

private def Fits (w : Fin 17 → ℕ) (k v : ℕ) : Prop :=
  (∑ a, w a) = v ∧ ∀ i : Fin 14, ∑ a ∈ univ.filter (fun a => use a i), w a ≤ k

private theorem meet : ∀ a b : Fin 17, ∃ i : Fin 14, use a i = true ∧ use b i = true := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem seedFits (r : Fin 21) : Fits (seed r) (21+r.val) (target (21+r.val)) := by
  unfold Fits
  fin_cases r <;> decide

private theorem stepFits : Fits step 21 69 := by unfold Fits; decide

/-- The seed at 21+r and a common 69-point replication attain the table throughout
every residue class of capacities at least 21. -/
theorem attainable (k : ℕ) (hk : 21 ≤ k) : Admits k (target k) := by
  let r : Fin 21 := ⟨k%21, Nat.mod_lt _ (by decide)⟩
  let q := k/21-1
  have eq : 21+r.val+21*q = k := by dsimp [r,q]; omega
  have res : k%21 = (21+r.val)%21 := by dsimp [r]; omega
  have tar : target k = target (21+r.val)+q*69 := by
    unfold target; rw [res]; split_ifs <;> omega
  let w := fun a => seed r a+q*step a
  refine cover_of_types use w ?_ ?_ meet
  · change (∑ a, (seed r a + q*step a)) = _
    rw [sum_add_distrib, ← Finset.mul_sum, (seedFits r).1, stepFits.1,tar]
  · intro i
    change (∑ a ∈ univ.filter (fun a => use a i), (seed r a+q*step a)) ≤ _
    rw [sum_add_distrib, ← Finset.mul_sum]
    have h := (seedFits r).2 i
    have l := Nat.mul_le_mul_left q (stepFits.2 i)
    omega

end Mills018.Seeds
