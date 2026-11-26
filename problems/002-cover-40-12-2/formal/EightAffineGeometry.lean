import CoreExtend8
import Incidence

/-! Finite projection facts for the punctured affine nine-point plane. -/
namespace CoverForty.EightAffine

open Finset Incidence

def core : Fin 8 → Finset Block :=
  CoreExtend.decode (CoreExtend.eightRepresentatives[2]!)

def ordinary : Finset Block := univ.filter fun i => i.val < 12

def missing : Finset Block := {0,1,2,3}

def direction : Fin 4 → Finset Block :=
  ![{0,10,11}, {1,6,9}, {2,5,7}, {3,4,8}]

def hitDirections (R : Finset Block) : Finset (Fin 4) :=
  univ.filter fun d => (R ∩ direction d).Nonempty

def goodSlots (D : Finset (Fin 4)) : Finset Block :=
  (D.biUnion direction) \ missing

theorem core_card : ∀ j, (core j).card = 4 := by decide +kernel
theorem core_ordinary : ∀ j, core j ⊆ ordinary := by decide +kernel
theorem ordinary_card : ordinary.card = 12 := by decide +kernel
theorem missing_card : missing.card = 4 := by decide +kernel
theorem direction_card : ∀ d, (direction d).card = 3 := by decide +kernel
theorem direction_ordinary : ∀ d, direction d ⊆ ordinary := by decide +kernel
theorem direction_disjoint : ∀ d e, d ≠ e → Disjoint (direction d) (direction e) :=
  by decide +kernel
theorem direction_good : ∀ d, (direction d \ missing).card = 2 := by decide +kernel
theorem ordinary_partition : ∀ i ∈ ordinary, ∃ d, i ∈ direction d := by decide +kernel

theorem ordinary_core_count : ∀ i ∈ ordinary,
    ((univ : Finset (Fin 8)).filter (fun j => i ∈ core j)).card = if i ∈ missing then 2 else 3 :=
  by decide +kernel

theorem goodSlots_card : ∀ D : Finset (Fin 4), (goodSlots D).card = 2 * D.card :=
  by decide +kernel

private def coreMask : Fin 8 → ℕ := ![113,897,1170,1348,1576,2248,2338,2580]

private def dirMask : Fin 4 → ℕ := ![3073,578,164,280]

private theorem coreBits : ∀ j i, (coreMask j).testBit i.val = decide (i ∈ core j) :=
  by decide +kernel

private theorem dirBits : ∀ d i, (dirMask d).testBit i.val = decide (i ∈ direction d) :=
  by decide +kernel

private theorem missingBits : ∀ i : Block, (15 : ℕ).testBit i.val = decide (i ∈ missing) :=
  by decide +kernel

private def maskCard (m : ℕ) : ℕ :=
  (List.ofFn (fun i : Block => if m.testBit i.val then 1 else 0)).sum

private def maskDirections (m : ℕ) : Finset (Fin 4) :=
  univ.filter fun d => (m &&& dirMask d) ≠ 0

private def maskFacts (m : ℕ) : Prop :=
  (∀ j, (m &&& coreMask j) ≠ 0) →
    3 ≤ maskCard m ∧
    (maskCard m = 3 → ∃ d, m = dirMask d) ∧
    (maskCard m = 4 → 3 ≤ (maskDirections m).card →
      (∃ j, m = coreMask j) ∨ m = 15 ∨ ((maskDirections m).card = 3 ∧ m &&& 15 = 0))

private instance (m : ℕ) : Decidable (maskFacts m) := by
  unfold maskFacts
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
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

private theorem land_support (m n : ℕ) (R T : Finset Block) (hm : m < 2^15)
    (mBits : ∀ i : Block, m.testBit i.val = decide (i ∈ R))
    (nBits : ∀ i : Block, n.testBit i.val = decide (i ∈ T)) :
    (m &&& n) ≠ 0 ↔ (R ∩ T).Nonempty := by
  constructor
  · intro nz
    by_contra empty
    apply nz
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases b : j < 15
    · let i : Block := ⟨j,b⟩
      have nor : ¬(i ∈ R ∧ i ∈ T) := fun h => empty ⟨i,mem_inter.mpr h⟩
      change (m.testBit i.val && n.testBit i.val) = _
      simpa [mBits,nBits] using (show i ∈ R → i ∉ T from fun hr ht => nor ⟨hr,ht⟩)
    · have hi : m < 2^j := hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow hi]
  · rintro ⟨i,hi⟩ eq
    obtain ⟨ir,it⟩ := mem_inter.mp hi
    have h : (m &&& n).testBit i.val = true := by simp [Nat.testBit_and,mBits,nBits,ir,it]
    simp [eq] at h

theorem affine_projection {R : Finset Block} (sub : R ⊆ ordinary)
    (hits : ∀ j, (R ∩ core j).Nonempty) :
    3 ≤ R.card ∧
    (R.card = 3 → ∃ d, R = direction d) ∧
    (R.card = 4 → 3 ≤ (hitDirections R).card →
      (∃ j, R = core j) ∨ R = missing ∨
        (hitDirections R).card = 3 ∧ Disjoint R missing) := by
  obtain ⟨m,hm,hbit⟩ := bits_to_nat 12 (fun i => decide ((Fin.castLE (by decide) i : Block) ∈ R))
  have hm' : m < 4096 := hm
  have hm15 : m < 2^15 := by omega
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
  have dirs : maskDirections m = hitDirections R := by
    ext d
    simp only [maskDirections,hitDirections,mem_filter,mem_univ,true_and]
    exact land_support m _ R _ hm15 bits (dirBits d)
  have identify (n : ℕ) (T : Finset Block)
      (bitsT : ∀ i : Block, n.testBit i.val = decide (i ∈ T)) (eq : m = n) : R = T := by
    ext i
    have matchBits : decide (i ∈ R) = decide (i ∈ T) := by rw [← bits,eq,bitsT]
    simpa using matchBits
  obtain ⟨lo,three,four⟩ := fact (fun j => (land_support m _ R _ hm15 bits (coreBits j)).mpr (hits j))
  rw [card] at lo three four
  rw [dirs] at four
  refine ⟨lo,fun h => ?_,fun h hDirs => ?_⟩
  · obtain ⟨d,eq⟩ := three h
    exact ⟨d,identify _ _ (dirBits d) eq⟩
  · rcases four h hDirs with ⟨j,eq⟩ | eq | ⟨size,eq⟩
    · exact Or.inl ⟨j,identify _ _ (coreBits j) eq⟩
    · exact Or.inr (Or.inl (identify _ _ missingBits eq))
    · refine Or.inr (Or.inr ⟨size,disjoint_left.mpr ?_⟩)
      intro i ir it
      exact (land_support m _ R _ hm15 bits missingBits).mpr ⟨i,mem_inter.mpr ⟨ir,it⟩⟩ eq

#print axioms affine_projection

end CoverForty.EightAffine
