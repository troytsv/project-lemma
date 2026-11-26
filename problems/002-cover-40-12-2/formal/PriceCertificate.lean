import Incidence

/-! Integer price certificates for residual physical points. -/

namespace CoverForty.PriceCertificate

open Finset Incidence

/-- A price for each resource certifies infeasibility when every residual
physical point costs at least a given unit and their combined capacity is smaller. -/
theorem sound {P R : Type*} [Fintype R] (S : Finset P)
    (usage : R → P → ℕ) (capacity price : R → ℕ) (unit : ℕ)
    (pointwise : ∀ x ∈ S, unit ≤ ∑ r, price r * usage r x)
    (bounds : ∀ r, ∑ x ∈ S, usage r x ≤ capacity r)
    (shortfall : (∑ r, price r * capacity r) < S.card * unit) : False := by
  apply shortfall.not_ge
  calc
    S.card * unit = ∑ _x ∈ S, unit := by simp
    _ ≤ ∑ x ∈ S, ∑ r, price r * usage r x := sum_le_sum pointwise
    _ = ∑ r, price r * ∑ x ∈ S, usage r x := by rw [sum_comm]; simp [mul_sum]
    _ ≤ ∑ r, price r * capacity r := sum_le_sum fun r _ =>
      Nat.mul_le_mul_left _ (bounds r)


/-- The coordinate load paid by one residual point. -/
def coordUse (R : Finset Block) (i : Block) : ℕ :=
  if i ∈ R then 1 else 0

/-- An intersection with each fixed type pays only for hits beyond the first. -/
def extraUse (R T : Finset Block) : ℕ := (R ∩ T).card - 1

def residualCapacity {d : ℕ} (core : Fin d → Finset Block) (i : Block) : ℕ :=
  12 - 2 * ∑ j, coordUse (core j) i

def priceCost {d : ℕ} (core : Fin d → Finset Block)
    (coordPrice : Block → ℕ) (extraPrice : Fin d → ℕ) (R : Finset Block) : ℕ :=
  (∑ i, coordPrice i * coordUse R i) + ∑ j, extraPrice j * extraUse R (core j)

/-- Every potential residual row is charged by the same certificate. The two
physical copies of each fixed four-type are supplied by an arbitrary embedding. -/
theorem exclude_doubled_core {d : ℕ} (B : Blocks) (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (core : Fin d → Finset Block) (four : ∀ j, (core j).card = 4)
    (slots : Fin d × Bool ↪ Point) (realizes : ∀ j c, row B (slots (j,c)) = core j)
    (coordPrice : Block → ℕ) (extraPrice : Fin d → ℕ) (unit : ℕ)
    (pointwise : ∀ R : Finset Block, (∀ j, 1 ≤ (R ∩ core j).card ∧ (R ∩ core j).card ≤ 3) →
      unit ≤ priceCost core coordPrice extraPrice R)
    (shortfall : ((∑ i, coordPrice i * residualCapacity core i) + ∑ j, extraPrice j * 2) <
      (40 - 2 * d) * unit) : False := by
  let fixed : Finset Point := univ.map slots
  let S : Finset Point := univ \ fixed
  have hcard : S.card = 40 - 2 * d := by
    simp [S, fixed, card_sdiff_of_subset (subset_univ _), Nat.mul_comm]
  have fixedCount (i : Block) :
      ∑ x ∈ fixed, coordUse (row B x) i = 2 * ∑ j, coordUse (core j) i := by
    simp only [fixed, sum_map, Fintype.sum_prod_type, realizes]
    simp [← mul_sum]
  have coordBound (i : Block) :
      ∑ x ∈ S, coordUse (row B x) i ≤ residualCapacity core i := by
    have hs : Disjoint S fixed := disjoint_left.mpr (by simp [S])
    have hu : S ∪ fixed = univ := sdiff_union_of_subset (subset_univ _)
    have hsplit := sum_union (f := fun x => coordUse (row B x) i) hs
    rw [hu, fixedCount] at hsplit
    have total : ∑ x : Point, coordUse (row B x) i = (B i).card := by
      simp [coordUse, row, sum_ite_mem]
    rw [total] at hsplit
    unfold residualCapacity
    have hcapacity := cap i
    omega
  have extraBound (j : Fin d) : ∑ x ∈ S, extraUse (row B x) (core j) ≤ 2 := by
    let p := slots (j,false)
    let q := slots (j,true)
    have pFixed : p ∈ fixed := mem_map.mpr ⟨_, mem_univ _, rfl⟩
    have qFixed : q ∈ fixed := mem_map.mpr ⟨_, mem_univ _, rfl⟩
    have hp : row B p = core j := realizes j false
    have hq : row B q = core j := realizes j true
    have neq : q ≠ p := by
      intro h
      have hf := congrArg Prod.snd (slots.injective h)
      simp at hf
    have sub : insert q S ⊆ univ.erase p := by
      intro x hx
      simp only [mem_erase, mem_univ, and_true]
      rcases mem_insert.mp hx with rfl | hx
      · exact neq
      · intro h
        subst x
        exact (mem_sdiff.mp hx).2 pFixed
    have cost := sum_le_sum_of_subset (f := excess B p) sub
    rw [sum_insert (show q ∉ S from fun h => (mem_sdiff.mp h).2 qFixed)] at cost
    have hqCost : excess B p q = 3 := by simp [excess, hits, hp, hq, four]
    have swap (x : Point) : excess B p x = extraUse (row B x) (core j) := by
      simp [excess, hits, extraUse, hp, inter_comm]
    rw [hqCost] at cost
    simp_rw [swap] at cost
    have hbudget := row_budget cap cover p
    have hrank : rank B p = 4 := by simp [rank, hp, four]
    simp_rw [hrank, swap] at hbudget
    omega
  have minPrice (x : Point) (hx : x ∈ S) : unit ≤ priceCost core coordPrice extraPrice (row B x) := by
    apply pointwise
    intro j
    have hmeet := positive_hits cover x (slots (j,false))
    have hcost := single_le_sum (f := fun y => extraUse (row B y) (core j))
      (fun _ _ => Nat.zero_le _) hx
    change 0 < (row B x ∩ row B (slots (j,false))).card at hmeet
    rw [realizes] at hmeet
    change (row B x ∩ core j).card - 1 ≤ ∑ y ∈ S, extraUse (row B y) (core j) at hcost
    have := extraBound j
    omega
  let usage : Block ⊕ Fin d → Point → ℕ :=
    Sum.elim (fun i x => coordUse (row B x) i) (fun j x => extraUse (row B x) (core j))
  let limits : Block ⊕ Fin d → ℕ := Sum.elim (residualCapacity core) (fun _ => 2)
  let prices : Block ⊕ Fin d → ℕ := Sum.elim coordPrice extraPrice
  apply sound S usage limits prices unit
  · intro x hx
    simpa [usage, prices, Fintype.sum_sum_type, priceCost] using minPrice x hx
  · rintro (i | j)
    · exact coordBound i
    · exact extraBound j
  · simpa [limits, prices, Fintype.sum_sum_type, hcard] using shortfall

#print axioms exclude_doubled_core


/-- Check a finite mask by computing the hits of each core row as a list sum. -/
private def maskUse (m : ℕ) (i : Block) : ℕ := if m.testBit i.val then 1 else 0

private def maskHit (m : ℕ) (T : List Block) : ℕ := (T.map (maskUse m)).sum

private def maskPass {d : ℕ} (core : Fin d → List Block)
    (coordPrice : Block → ℕ) (extraPrice : Fin d → ℕ) (unit m : ℕ) : Prop :=
  (∀ j, 1 ≤ maskHit m (core j) ∧ maskHit m (core j) ≤ 3) →
    unit ≤ (List.ofFn fun i : Block => coordPrice i * maskUse m i).sum +
      (List.ofFn fun j => extraPrice j * (maskHit m (core j) - 1)).sum

private instance {d : ℕ} (core : Fin d → List Block)
    (coordPrice : Block → ℕ) (extraPrice : Fin d → ℕ) (unit m : ℕ) :
    Decidable (maskPass core coordPrice extraPrice unit m) := by
  unfold maskPass
  infer_instance

private theorem bits_to_nat (n : ℕ) (f : Fin n → Bool) :
    ∃ m, m < 2^n ∧ ∀ i : Fin n, m.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨m, hm, hf⟩ := ih (fun i => f i.succ)
    let b : ℕ := if f 0 then 1 else 0
    have hb : b < 2^1 := by unfold b; split <;> decide
    refine ⟨2^1 * m + b, ?_, ?_⟩
    · rw [Nat.pow_succ]
      omega
    · intro i
      rw [Nat.testBit_two_pow_mul_add m hb]
      refine Fin.cases ?_ ?_ i
      · cases he : f 0 <;> simp [b, he]
      · intro j
        simpa using hf j

/-- The mask calculation checks all subsets of the first thirteen coordinates.
The last two coordinates affect neither core hits nor the coordinate price. -/
private theorem pointwise_of_mask_check {d : ℕ} (core : Fin d → List Block)
    (nodup : ∀ j, (core j).Nodup) (coordPrice : Block → ℕ) (extraPrice : Fin d → ℕ)
    (coreBound : ∀ j i, i ∈ core j → i.val < 13)
    (priceBound : ∀ i : Block, 13 ≤ i.val → coordPrice i = 0)
    (unit : ℕ)
    (check : ∀ (a : Fin 8) (q z : Fin 32),
      maskPass core coordPrice extraPrice unit (a.val * 1024 + q.val * 32 + z.val))
    (R : Finset Block)
    (allowed : ∀ j, 1 ≤ (R ∩ (core j).toFinset).card ∧ (R ∩ (core j).toFinset).card ≤ 3) :
    unit ≤ priceCost (fun j => (core j).toFinset) coordPrice extraPrice R := by
  obtain ⟨m, hm, hbit⟩ := bits_to_nat 13 (fun i => decide (Fin.castLE (by decide) i ∈ R))
  let a : Fin 8 := ⟨m / 1024, by omega⟩
  let q : Fin 32 := ⟨m / 32 % 32, Nat.mod_lt _ (by decide)⟩
  let z : Fin 32 := ⟨m % 32, Nat.mod_lt _ (by decide)⟩
  have digits : a.val * 1024 + q.val * 32 + z.val = m := by
    dsimp [a, q, z]
    omega
  have accepted := check a q z
  rw [digits] at accepted
  have huse (i : Block) (hi : i.val < 13) : maskUse m i = coordUse R i := by
    have h := hbit ⟨i.val, hi⟩
    have eq : (Fin.castLE (by decide) (⟨i.val, hi⟩ : Fin 13) : Block) = i := Fin.ext rfl
    change m.testBit i.val = decide (Fin.castLE (by decide) (⟨i.val, hi⟩ : Fin 13) ∈ R) at h
    simp [maskUse, coordUse, h, eq]
  have hhits (j : Fin d) : maskHit m (core j) = (R ∩ (core j).toFinset).card := by
    rw [maskHit, List.map_congr_left (fun i hi => huse i (coreBound j i hi)),
      ← List.sum_toFinset (coordUse R) (nodup j)]
    change (∑ i ∈ (core j).toFinset, if i ∈ R then 1 else 0) = _
    rw [← sum_filter]
    simp [filter_mem_eq_inter, inter_comm]
  have weighted (i : Block) : coordPrice i * maskUse m i = coordPrice i * coordUse R i := by
    by_cases hi : i.val < 13
    · rw [huse i hi]
    · simp [priceBound i (by omega)]
  unfold maskPass at accepted
  simp_rw [hhits, List.sum_ofFn, weighted] at accepted
  exact accepted allowed

-- The two concrete rows of checkpoint2/extension/ten.json.
def tenCore1 : Fin 10 → List Block :=
  ![[0, 1, 2, 3],
    [0, 4, 5, 6],
    [0, 7, 8, 9],
    [3, 4, 7, 10],
    [1, 5, 8, 10],
    [2, 5, 7, 11],
    [1, 4, 9, 11],
    [1, 6, 7, 12],
    [2, 4, 8, 12],
    [0, 10, 11, 12]]

def tenCore2 : Fin 10 → List Block :=
  ![[0, 1, 2, 3],
    [0, 4, 5, 6],
    [0, 7, 8, 9],
    [2, 6, 7, 10],
    [1, 5, 9, 10],
    [1, 4, 7, 11],
    [2, 5, 8, 11],
    [1, 6, 8, 12],
    [2, 4, 9, 12],
    [0, 10, 11, 12]]

private def tenCoord1 (i : Block) : ℕ := if i = 3 ∨ i = 6 ∨ i = 9 then 3 else 0
private def tenCoord2 (i : Block) : ℕ := if i = 3 then 2 else 0

private def tenExtra1 : Fin 10 → ℕ := ![1, 1, 1, 1, 2, 2, 1, 1, 2, 2]
private def tenExtra2 : Fin 10 → ℕ := ![1, 0, 1, 1, 1, 1, 0, 0, 1, 1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tenCheck1 : ∀ (a : Fin 8) (q z : Fin 32),
    maskPass tenCore1 tenCoord1 tenExtra1 6 (a.val * 1024 + q.val * 32 + z.val) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tenCheck2 : ∀ (a : Fin 8) (q z : Fin 32),
    maskPass tenCore2 tenCoord2 tenExtra2 2 (a.val * 1024 + q.val * 32 + z.val) := by
  decide +kernel

theorem exclude_ten_core_one (B : Blocks) (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (slots : Fin 10 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = (tenCore1 j).toFinset) : False := by
  exact exclude_doubled_core B cap cover (fun j => (tenCore1 j).toFinset) (by decide)
    slots realizes tenCoord1 tenExtra1 6
    (pointwise_of_mask_check tenCore1 (by decide) tenCoord1 tenExtra1
      (by decide) (by decide) 6 tenCheck1)
    (by decide)

theorem exclude_ten_core_two (B : Blocks) (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (slots : Fin 10 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = (tenCore2 j).toFinset) : False := by
  exact exclude_doubled_core B cap cover (fun j => (tenCore2 j).toFinset) (by decide)
    slots realizes tenCoord2 tenExtra2 2
    (pointwise_of_mask_check tenCore2 (by decide) tenCoord2 tenExtra2
      (by decide) (by decide) 2 tenCheck2)
    (by decide)

-- Positive controls achieve the minimum. Dropping the first excess price
-- makes the same admissible masks underpriced.
example : maskPass tenCore1 tenCoord1 tenExtra1 6 23 := by decide
example : maskPass tenCore2 tenCoord2 tenExtra2 2 7 := by decide
example : ¬ maskPass tenCore1 tenCoord1 (fun j => if j = 0 then 0 else tenExtra1 j) 6 23 := by
  decide
example : ¬ maskPass tenCore2 tenCoord2 (fun j => if j = 0 then 0 else tenExtra2 j) 2 7 := by
  decide

#print axioms exclude_ten_core_one
#print axioms exclude_ten_core_two

end CoverForty.PriceCertificate
