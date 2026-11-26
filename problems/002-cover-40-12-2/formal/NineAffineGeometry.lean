import Incidence

/-! Finite affine geometry for the last normalized nine-line representative. -/
namespace CoverForty.NineAffine
open Finset Incidence

def core : Fin 9 → Finset Block :=
  ![{0,1,2,3}, {0,4,5,6}, {0,7,8,9}, {1,4,7,10}, {2,6,8,10},
    {3,5,9,10}, {3,6,7,11}, {1,5,8,11}, {2,4,9,11}]

def ordinary : Finset Block := univ.filter fun i => i.val < 12

def direction : Fin 4 → Finset Block :=
  ![{0,10,11}, {1,6,9}, {2,5,7}, {3,4,8}]

theorem core_card : ∀ j, (core j).card = 4 := by decide
theorem core_ordinary : ∀ j, core j ⊆ ordinary := by decide
theorem ordinary_card : ordinary.card = 12 := by decide
theorem direction_card : ∀ d, (direction d).card = 3 := by decide
theorem direction_ordinary : ∀ d, direction d ⊆ ordinary := by decide
theorem direction_disjoint : ∀ d e, d ≠ e → Disjoint (direction d) (direction e) := by decide
theorem ordinary_core_count : ∀ i ∈ ordinary,
    ((univ : Finset (Fin 9)).filter (fun j => i ∈ core j)).card = 3 := by decide

private def coreMask : Fin 9 → ℕ := ![15,113,897,1170,1348,1576,2248,2338,2580]
private def dirMask : Fin 4 → ℕ := ![3073,578,164,280]

private theorem coreBits : ∀ j i, (coreMask j).testBit i.val = decide (i ∈ core j) := by decide
private theorem dirBits : ∀ d i, (dirMask d).testBit i.val = decide (i ∈ direction d) := by decide

private def maskCard (m : ℕ) : ℕ :=
  (List.ofFn (fun i : Block => if m.testBit i.val then 1 else 0)).sum

private def maskFacts (m : ℕ) : Prop :=
  (∀ j, (m &&& coreMask j) ≠ 0) →
  3 ≤ maskCard m ∧
    (maskCard m = 3 → ∃ d, m = dirMask d) ∧
    (maskCard m = 4 → (∃ j, m = coreMask j) ∨ ∃ d, (m &&& dirMask d) = dirMask d)

private instance (m : ℕ) : Decidable (maskFacts m) := by
  unfold maskFacts
  infer_instance

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem all_projections : ∀ (a b c : Fin 16),
    maskFacts (a.val * 256 + b.val * 16 + c.val) := by
  decide +kernel

private theorem bits_to_nat (n : ℕ) (f : Fin n → Bool) :
    ∃ m, m < 2^n ∧ ∀ i : Fin n, m.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨m,hm,hf⟩ := ih (fun i => f i.succ)
    let b : ℕ := if f 0 then 1 else 0
    have hb : b < 2^1 := by unfold b; split <;> decide
    refine ⟨2^1*m+b,?_,?_⟩
    · rw [Nat.pow_succ]
      omega
    · intro i
      rw [Nat.testBit_two_pow_mul_add m hb]
      refine Fin.cases ?_ ?_ i
      · cases he : f 0 <;> simp [b,he]
      · intro j
        simpa using hf j

theorem affine_projection {R : Finset Block} (sub : R ⊆ ordinary)
    (hits : ∀ j, (R ∩ core j).Nonempty) :
    3 ≤ R.card ∧
      (R.card = 3 → ∃ d, R = direction d) ∧
      (R.card = 4 → (∃ j, R = core j) ∨ ∃ d, direction d ⊆ R) := by
  obtain ⟨m,hm,hbit⟩ := bits_to_nat 12 (fun i => decide ((Fin.castLE (by decide) i : Block) ∈ R))
  have hm' : m < 4096 := hm
  have bits (i : Block) : m.testBit i.val = decide (i ∈ R) := by
    by_cases hi : i.val < 12
    · exact hbit ⟨i.val,hi⟩
    · have no : i ∉ R := fun h => hi ((mem_filter.mp (sub h)).2)
      rw [decide_eq_false no]
      exact Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  let a : Fin 16 := ⟨m / 256,by omega⟩
  let b : Fin 16 := ⟨m / 16 % 16,Nat.mod_lt _ (by decide)⟩
  let c : Fin 16 := ⟨m % 16,Nat.mod_lt _ (by decide)⟩
  have digits : a.val*256+b.val*16+c.val = m := by
    dsimp [a,b,c]
    omega
  have fact := all_projections a b c
  rw [digits] at fact
  have card : maskCard m = R.card := by
    unfold maskCard
    simp_rw [bits,decide_eq_true_eq,List.sum_ofFn]
    rw [← card_filter]
    simp
  have mcover (j : Fin 9) : (m &&& coreMask j) ≠ 0 := by
    obtain ⟨i,hi⟩ := hits j
    obtain ⟨hr,hc⟩ := mem_inter.mp hi
    have eq : (m &&& coreMask j).testBit i.val = true := by
      simp [bits,coreBits,hr,hc]
    intro zero
    simp [zero] at eq
  obtain ⟨lo,three,four⟩ := fact mcover
  rw [card] at lo three four
  refine ⟨lo,?_,?_⟩
  · intro h
    obtain ⟨d,eq⟩ := three h
    refine ⟨d,?_⟩
    ext i
    have matchBits : decide (i ∈ R) = decide (i ∈ direction d) := by
      rw [← bits,eq,dirBits]
    simpa using matchBits
  · intro h
    rcases four h with ⟨j,eq⟩ | ⟨d,eq⟩
    · refine Or.inl ⟨j,?_⟩
      ext i
      have matchBits : decide (i ∈ R) = decide (i ∈ core j) := by
        rw [← bits,eq,coreBits]
      simpa using matchBits
    · refine Or.inr ⟨d,?_⟩
      intro i hi
      have bit := congrArg (fun n : ℕ => n.testBit i.val) eq
      simpa [bits,dirBits,hi] using bit

#print axioms affine_projection
end CoverForty.NineAffine
