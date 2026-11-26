import RowKnapsack
import Mathlib.Algebra.Order.Floor.Ring

namespace CoverForty.ProfileChecker

def rowBudget (m : Nat) : Nat := 20 - 4*m

def projection (k : Nat) : ℚ := (k : ℚ) / (36 - 6*(k : ℚ))
def lowNorm (k : Nat) : ℚ := 44/15 - projection k
def highNorm (k : Nat) : ℚ := 10/3 - 4*projection k
def lowShift (k : Nat) : ℚ := 1/15 + projection k
def mixedShift (k : Nat) : ℚ := 1/3 + 2*projection k
def highShift (k : Nat) : ℚ := 2/3 + 4*projection k
def lowLinear (k : Nat) : ℚ := 1 - 2*lowShift k

def slack (k m : Nat) (w : ℚ) : ℚ :=
  2*w*((min 3 (5/m) : Nat) - 2*mixedShift k) - m*lowLinear k

def direction (m n : Nat) : ℚ :=
  if m = 1 ∧ n = 4 then 1 else if m = 4 ∧ n = 1 then -1 else 0

def rowGain (k m n e : Nat) (W : Nat → ℚ) (transfer : ℚ) : ℚ :=
  W m * W n * ((e : ℚ) - highShift k)^2 + direction m n * transfer * e
    - slack k m (W m) * (n*e : Nat)

def cap (m n : Nat) : Nat := min 3 (rowBudget n / m)

def choice (scale k m n e : Nat) (W : Nat → ℚ) (transfer : ℚ) : RowKnapsack.Choice :=
  ⟨n*e, ⌈(scale : ℚ)*rowGain k m n e W transfer⌉⟩

def rowOptions (scale k m n : Nat) (W : Nat → ℚ) (transfer : ℚ) :
    List RowKnapsack.Choice :=
  (List.range (cap m n + 1)).map fun e => choice scale k m n e W transfer

def rowBound (scale k m : Nat) (otherSizes : List Nat) (W : Nat → ℚ)
    (transfer : ℚ) : ℚ :=
  let groups := otherSizes.map fun n => rowOptions scale k m n W transfer
  ((RowKnapsack.bound (rowBudget m) groups).getD 0 : ℚ) / scale
    + slack k m (W m) * rowBudget m

/-- The exact total cost and adjusted gain for one row. -/
inductive RowSelection (k m : Nat) (W : Nat → ℚ) (tr : ℚ) :
    List Nat → Nat → ℚ → Prop
  | nil : RowSelection k m W tr [] 0 0
  | cons {n e c : Nat} {g : ℚ} {ns : List Nat} (ok : e ≤ cap m n)
      (tail : RowSelection k m W tr ns c g) :
      RowSelection k m W tr (n :: ns) (n*e + c) (rowGain k m n e W tr + g)

private theorem rowSelection_discretizes {scale k m c : Nat} {g tr : ℚ}
    {W : Nat → ℚ} {ns : List Nat} (sel : RowSelection k m W tr ns c g) :
    ∃ G : Int, RowKnapsack.Achievable (ns.map fun n => rowOptions scale k m n W tr) c G
      ∧ (scale : ℚ)*g ≤ G := by
  induction sel with
  | nil => exact ⟨0, .nil, by simp⟩
  | @cons n e c g ns ok tail ih =>
    obtain ⟨G,sel,bound⟩ := ih
    refine ⟨(choice scale k m n e W tr).gain + G, RowKnapsack.Achievable.cons (x := choice scale k m n e W tr) ?_ sel, ?_⟩
    · apply List.mem_map.mpr
      exact ⟨e,List.mem_range.mpr (by omega),rfl⟩
    · push_cast
      simp only [choice, mul_add]
      exact add_le_add (Int.le_ceil _) bound

theorem rowBound_sound {scale k m c : Nat} {g tr : ℚ} {W : Nat → ℚ} {ns : List Nat}
    (scalePos : 0 < scale) (sel : RowSelection k m W tr ns c g) (fits : c ≤ rowBudget m) :
    g + slack k m (W m) * rowBudget m ≤ rowBound scale k m ns W tr := by
  obtain ⟨G,selection,gb⟩ := rowSelection_discretizes (scale := scale) sel
  obtain ⟨M,e,le⟩ := RowKnapsack.bound_sound selection fits
  dsimp only [rowBound]
  rw [e]
  simp only [Option.getD_some]
  refine add_le_add ?_ le_rfl
  apply (le_div_iff₀ (by exact_mod_cast scalePos)).2
  rw [mul_comm]
  exact gb.trans (by exact_mod_cast le)

def unsaturated (sizes : List Nat) : List Nat := sizes.filter (· < 5)

def trace (k : Nat) (sizes : List Nat) (W : Nat → ℚ) : ℚ :=
  20*lowNorm k + highNorm k * (sizes.map W).sum

def baseEnergy (k : Nat) (sizes : List Nat) (W : Nat → ℚ) : ℚ :=
  20*(lowNorm k)^2 + 380*(lowShift k)^2 + 100*lowLinear k + 52 +
    (sizes.map fun m => 40*(mixedShift k)^2 * W m + (highNorm k)^2 * (W m)^2).sum

def energy (scale k : Nat) (sizes : List Nat) (W : Nat → ℚ) (transfer : ℚ) : ℚ :=
  baseEnergy k sizes W +
    (sizes.map fun m => rowBound scale k m (sizes.erase m) W transfer).sum

structure Witness where
  scale : Nat
  weights : List ℚ
  transfer : ℚ
  deriving Repr

def Witness.weight (wit : Witness) (m : Nat) : ℚ := wit.weights[m-1]?.getD 0

def Valid (profile : List Nat) (wit : Witness) : Prop :=
  let k := profile.count 5
  let sizes := unsaturated profile
  0 < wit.scale ∧ (∀ m ∈ List.range 6, 0 ≤ wit.weight m) ∧
    0 < trace k sizes wit.weight ∧
    (14 - (k : ℚ))*energy wit.scale k sizes wit.weight wit.transfer <
      (trace k sizes wit.weight)^2

instance (profile : List Nat) (wit : Witness) : Decidable (Valid profile wit) := by
  unfold Valid
  infer_instance


/-- Descending profile having the supplied counts of sizes one through five. -/
def profileOf (n1 n2 n3 n4 n5 : Nat) : List Nat :=
  List.replicate n5 5 ++ List.replicate n4 4 ++ List.replicate n3 3 ++
    List.replicate n2 2 ++ List.replicate n1 1

def profiles : List (List Nat) :=
  (List.range 5).flatMap fun n5 =>
    (List.range ((20 - 5*n5)/4 + 1)).flatMap fun n4 =>
      (List.range ((20 - 5*n5 - 4*n4)/3 + 1)).flatMap fun n3 =>
        (List.range ((20 - 5*n5 - 4*n4 - 3*n3)/2 + 1)).map fun n2 =>
          profileOf (20 - 5*n5 - 4*n4 - 3*n3 - 2*n2) n2 n3 n4 n5

theorem profileOf_mem {n1 n2 n3 n4 n5 : Nat}
    (hs : n1 + 2*n2 + 3*n3 + 4*n4 + 5*n5 = 20) :
    profileOf n1 n2 n3 n4 n5 ∈ profiles := by
  unfold profiles
  apply List.mem_flatMap.mpr
  refine ⟨n5,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨n4,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨n3,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨n2,List.mem_range.mpr (by omega),?_⟩
  have e : 20 - 5*n5 - 4*n4 - 3*n3 - 2*n2 = n1 := by omega
  rw [e]

theorem profiles_length : profiles.length = 192 := by decide +kernel


private theorem count_weighted_sum (sizes : List Nat)
    (hm : ∀ x ∈ sizes, 1 ≤ x ∧ x ≤ 5) :
    sizes.count 1 + 2*sizes.count 2 + 3*sizes.count 3 + 4*sizes.count 4 +
      5*sizes.count 5 = sizes.sum := by
  induction sizes with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨lo,hi⟩ := hm x List.mem_cons_self
    specialize ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
    interval_cases x <;> simp <;> omega

theorem exists_profile (sizes : List Nat) (hs : sizes.sum = 20)
    (hm : ∀ x ∈ sizes, 1 ≤ x ∧ x ≤ 5) : ∃ p ∈ profiles, p.Perm sizes := by
  let p := profileOf (sizes.count 1) (sizes.count 2) (sizes.count 3)
    (sizes.count 4) (sizes.count 5)
  refine ⟨p, profileOf_mem ((count_weighted_sum sizes hm).trans hs), ?_⟩
  apply List.perm_iff_count.mpr
  intro a
  by_cases h : 1 ≤ a ∧ a ≤ 5
  · obtain ⟨lo,hi⟩ := h
    interval_cases a <;> simp [p,profileOf,List.count_replicate]
  · have ne (b : Nat) (hb : 1 ≤ b ∧ b ≤ 5) : b ≠ a := by
      rintro rfl
      exact h hb
    have ha : a ∉ sizes := fun ha => h (hm a ha)
    simp [p,profileOf,List.count_replicate,List.count_eq_zero_of_not_mem ha,
      ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),ne 4 (by decide),ne 5 (by decide)]

end CoverForty.ProfileChecker
