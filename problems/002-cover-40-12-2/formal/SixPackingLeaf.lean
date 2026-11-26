import SixPackingProgram
import SmallCoreOrbitSix

/-! Finite rank-five leaf tests for any exact doubled layout. -/
namespace CoverForty.SixPacking

open Finset Incidence SmallCore BranchPrice PackingSearch GradedPrice
open FivePacking (support support_card_le)

private theorem choose_complete (L : List Block) {n : ℕ} {R : Mask}
    (sub : R ⊆ L.toFinset) (size : R.card = n) :
    ∃ m ∈ chooseMasks L n, maskRow m = R := by
  induction L generalizing n R with
  | nil =>
    have e : R = ∅ := by simpa using sub
    subst R
    have hz : n = 0 := by simpa using size.symm
    subst n
    exact ⟨0,by simp [chooseMasks],maskRow_zero⟩
  | cons i is ih =>
    cases n with
    | zero =>
      have eq : R = ∅ := card_eq_zero.mp size
      exact ⟨0,by simp [chooseMasks],maskRow_zero.trans eq.symm⟩
    | succ n =>
      by_cases hi : i ∈ R
      · have narrower : R.erase i ⊆ is.toFinset := by
          intro x hx
          have h := List.mem_toFinset.mp (sub (mem_of_mem_erase hx))
          rcases List.mem_cons.mp h with e | h
          · exact False.elim ((mem_erase.mp hx).1 e)
          · exact List.mem_toFinset.mpr h
        have card : (R.erase i).card = n := by
          have := card_erase_add_one hi
          omega
        obtain ⟨m,hm,eq⟩ := ih narrower card
        refine ⟨m ||| 2^i.val,?_,?_⟩
        · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨m,hm,rfl⟩))
        · rw [maskRow_add_bit,eq,insert_erase hi]
      · have narrower : R ⊆ is.toFinset := by
          intro x hx
          have h := List.mem_toFinset.mp (sub hx)
          rcases List.mem_cons.mp h with rfl | h
          · exact False.elim (hi hx)
          · exact List.mem_toFinset.mpr h
        obtain ⟨m,hm,eq⟩ := ih narrower size
        exact ⟨m,List.mem_append.mpr (Or.inr hm),eq⟩

private theorem mask_complete {n : ℕ} {R : Mask} (size : R.card = n) :
    ∃ m ∈ chooseMasks (List.finRange 15) n, maskRow m = R :=
  choose_complete _ (fun i _ => List.mem_toFinset.mpr (List.mem_finRange i)) size

private theorem and_ne_zero {a b : ℕ} (h : (maskRow a ∩ maskRow b).Nonempty) :
    a &&& b ≠ 0 := by
  rw [← maskRow_and] at h
  intro bad
  rw [bad,maskRow_zero] at h
  exact Finset.not_nonempty_empty h

private theorem charge_raw (xs : List ℕ) (r : ℕ) :
    prefixCharge (rowsOfMasks xs) (maskRow r) = (xs.map (maskExtra r)).sum := by
  have eq : maskExtra r = fun m => rowExcess (maskRow r) (maskRow m) :=
    funext (fun m => maskExtra_eq r m)
  simp [eq,prefixCharge,rowsOfMasks,List.map_map,Function.comp_def]

private theorem load_raw (xs : List ℕ) (i : Block) :
    prefixLoad (rowsOfMasks xs) i = (xs.map fun m => bitUse m i).sum := by
  induction xs with
  | nil => simp [prefixLoad,rowsOfMasks]
  | cons x xs ih =>
    by_cases hx : i ∈ maskRow x
    · have bit := (mem_maskRow x i).mp hx
      simp [prefixLoad,rowsOfMasks,bitUse,hx,bit] at ih ⊢
      omega
    · have bit : x.testBit i.val = false := Bool.eq_false_iff.mpr (fun h => hx ((mem_maskRow x i).mpr h))
      simpa [prefixLoad,rowsOfMasks,bitUse,hx,bit] using ih

private theorem mask_row_mem {xs : List ℕ} {r : ℕ} (hr : r ∈ xs) :
    maskRow r ∈ (rowsOfMasks xs).toFinset := by
  simpa [rowsOfMasks] using List.mem_map_of_mem (f := maskRow) hr

def RootTest {d : ℕ} (codes : Fin d → ℕ) (pool : List ℕ) (m : ℕ) : Prop :=
  (∀ j : Fin d, codes j &&& m ≠ 0) → (∑ j : Fin d, maskExtra (codes j) m) ≤ 2 → m ∈ pool

instance {d : ℕ} (codes : Fin d → ℕ) (pool : List ℕ) (m : ℕ) :
    Decidable (RootTest codes pool m) := by unfold RootTest; infer_instance

theorem root_possible {d : ℕ} (codes : Fin d → ℕ) (small : d ≤ 10)
    (shape : ∀ j, (core codes j).card = 4)
    (base_slots : base codes = (univ : Finset (Fin d × Bool)).val.map (fun t => core codes t.1))
    {pool : List ℕ} (checked : ∀ m ∈ chooseMasks (List.finRange 15) 4, RootTest codes pool m)
    {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (slots : Fin d × Bool ↪ Point) (realizes : ∀ j c, row B (slots (j,c)) = core codes j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core codes j = T) :
    State codes (20 - 2*d) [] pool := by
  obtain ⟨F,real,sz,dom⟩ := structural_pool codes small shape base_slots full cov slots realizes all
  refine ⟨F,real,by simp [support],?_,sz⟩
  intro T ht
  obtain ⟨size,_,allHits,cost⟩ := dom T ht
  obtain ⟨m,hm,rfl⟩ := mask_complete size
  have raw : (∑ j : Fin d, maskExtra (codes j) m) ≤ 2 := by
    simp only [maskExtra_eq]
    exact cost
  have enters := checked m hm (fun j => and_ne_zero (allHits j)) raw
  exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem enters))

/-- Prescribed singleton masks may seed the search. Every remaining mask covers
each prescribed point and satisfies the doubled-core intersection budget. -/
theorem marked_root_possible {d : ℕ} (codes : Fin d → ℕ) (small : d ≤ 10)
    (shape : ∀ j, (core codes j).card = 4)
    (base_slots : base codes = (univ : Finset (Fin d × Bool)).val.map (fun t => core codes t.1))
    {fixed pool : List ℕ}
    (checked : ∀ m ∈ chooseMasks (List.finRange 15) 4,
      (∀ j, codes j &&& m ≠ 0) → (∑ j, maskExtra (codes j) m) ≤ 2 →
      (∀ a ∈ fixed, a &&& m ≠ 0) → m ∈ fixed ∨ m ∈ pool)
    {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (slots : Fin d × Bool ↪ Point) (realizes : ∀ j c, row B (slots (j,c)) = core codes j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core codes j = T)
    (marks : ∀ a ∈ fixed, ∃ x ∈ low B \ fixedPoints slots, row B x = maskRow a) :
    State codes (20 - 2*d) fixed pool := by
  let K := low B \ fixedPoints slots
  let F := K.image (row B)
  obtain ⟨real,sz,dom⟩ := physical_singleton_pool codes small shape base_slots full cov slots realizes all
  refine ⟨F,real,?_,?_,sz⟩
  · intro T ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨x,hx,e⟩ := marks a ha
    exact mem_image.mpr ⟨x,hx,e⟩
  · intro T ht
    obtain ⟨size,_,hits,cost⟩ := dom T ht
    obtain ⟨m,hm,rfl⟩ := mask_complete size
    obtain ⟨y,_,ey⟩ := mem_image.mp ht
    have hmks (a : ℕ) (ha : a ∈ fixed) : a &&& m ≠ 0 := by
      obtain ⟨x,_,ex⟩ := marks a ha
      apply and_ne_zero
      rw [← ex,← ey]
      exact card_pos.mp (positive_hits cov x y)
    have budget : (∑ j : Fin d, maskExtra (codes j) m) ≤ 2 := by
      simp only [maskExtra_eq]
      exact cost
    have hr := checked m hm (fun j => and_ne_zero (hits j)) budget hmks
    rcases hr with h | h
    · exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem h))
    · exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem h))

inductive BoundaryWitness where
  | emptyPool
  | unpayable (r : ℕ)
  | missing (i : Block)
  | forced (i : Block)

def rawRoom (rows : List ℕ) (r : ℕ) := 8 - (rows.map (maskExtra r)).sum

def rawLoad (rows : List ℕ) (i : Block) := (rows.map fun m => bitUse m i).sum

def rawFits (rows : List ℕ) (m : ℕ) : Prop :=
  (∀ r ∈ rows, r &&& m ≠ 0) ∧
    (∀ r ∈ rows, maskExtra r m ≤ rawRoom rows r) ∧
    ∀ i : Block, m.testBit i.val = true → rawLoad rows i < 12

instance (rows : List ℕ) (m : ℕ) : Decidable (rawFits rows m) := by unfold rawFits; infer_instance

private theorem rawFits_of_fits {rows : List ℕ} {m : ℕ}
    (fit : FitsFive (rowsOfMasks rows) (maskRow m)) : rawFits rows m := by
  refine ⟨fun r hr => and_ne_zero (fit.1 _ (mask_row_mem hr)).1,?_,?_⟩
  · intro r hr
    have pair := fit.1 _ (mask_row_mem hr)
    have eq : rawRoom rows r = protectedRoom (rowsOfMasks rows) (maskRow r) := by
      rw [protectedRoom,charge_raw,rawRoom]
    rw [eq,maskExtra_eq]
    exact pair.2
  · intro i hi
    rw [rawLoad,← load_raw]
    exact fit.2 i ((mem_maskRow m i).mpr hi)

def BoundaryWitness.Checked (w : BoundaryWitness) (rows : List ℕ) : Prop :=
  let pool := chooseMasks (List.finRange 15) 5
  match w with
  | .emptyPool => ∀ m ∈ pool, ¬rawFits rows m
  | .unpayable r => r ∈ rows ∧ 0 < rawRoom rows r ∧
      ∀ m ∈ pool, rawFits rows m → maskExtra r m = 0
  | .missing i => rawLoad rows i < 12 ∧
      ∀ m ∈ pool, rawFits rows m → m.testBit i.val = false
  | .forced i => ∀ m ∈ pool, rawFits rows m → m.testBit i.val = true

instance (w : BoundaryWitness) (rows : List ℕ) : Decidable (w.Checked rows) := by
  cases w <;> unfold BoundaryWitness.Checked <;> infer_instance

theorem BoundaryWitness.refutes (w : BoundaryWitness) {rows : List ℕ}
    (checks : w.Checked rows) (h : BoundaryGood (rowsOfMasks rows)) : False := by
  have passes (M : Mask) (hM : M ∈ eligibleFive (rowsOfMasks rows)) :
      ∃ m ∈ chooseMasks (List.finRange 15) 5, maskRow m = M ∧ rawFits rows m := by
    obtain ⟨domain,fits⟩ := mem_filter.mp hM
    obtain ⟨m,hm,eq⟩ := mask_complete (mem_powersetCard.mp domain).2
    exact ⟨m,hm,eq,rawFits_of_fits (eq.symm ▸ fits)⟩
  cases w with
  | emptyPool =>
    obtain ⟨M,hM⟩ := h.high_exists
    obtain ⟨m,hm,_,fits⟩ := passes M hM
    exact checks m hm fits
  | unpayable r =>
    obtain ⟨listed,room,zero⟩ := checks
    have hr : 0 < protectedRoom (rowsOfMasks rows) (maskRow r) := by
      simpa only [protectedRoom,charge_raw,rawRoom] using room
    obtain ⟨M,hM,extra⟩ := h.pays_excess _ (mask_row_mem listed) hr
    obtain ⟨m,hm,rfl,fits⟩ := passes M hM
    have z := zero m hm fits
    rw [maskExtra_eq,PriceCertificate.extraUse] at z
    omega
  | missing i =>
    obtain ⟨room,none⟩ := checks
    have hr : prefixLoad (rowsOfMasks rows) i < 12 := by simpa only [load_raw,rawLoad] using room
    obtain ⟨M,hM,m⟩ := h.fills_coordinate i hr
    obtain ⟨n,hn,rfl,fits⟩ := passes M hM
    have no := none n hn fits
    rw [mem_maskRow,no] at m
    cases m
  | forced i =>
    obtain ⟨M,hM,m⟩ := h.avoids_coordinate i
    obtain ⟨n,hn,rfl,fits⟩ := passes M hM
    exact m ((mem_maskRow n i).mpr (checks n hn fits))

theorem boundary_refuted {d : ℕ} (codes : Fin d → ℕ) (small : d ≤ 10)
    {chosen : List ℕ} (count : chosen.length = 20 - 2*d) (unique : (chosen.map maskRow).Nodup)
    (w : BoundaryWitness) (checks : w.Checked (baseCodes codes ++ chosen)) :
    ¬ State codes (20 - 2*d) chosen [] := by
  rintro ⟨F,real,sub,sup,sz⟩
  have eq : F = support chosen := eq_of_subset_of_card_le
    (by simpa [support] using sup) (card_le_card sub)
  have size : (support chosen).card = 20 - 2*d := by
    unfold support
    rw [List.toFinset_card_of_nodup unique,List.length_map,count]
  subst F
  have boundary := realized_boundary codes real small size
  have rows : rowsOfMasks (baseCodes codes ++ chosen) = base codes + (support chosen).val := by
    simp only [base,rowsOfMasks,support,List.map_append]
    rw [← List.dedup_eq_self.mpr unique]
    simp
  exact w.refutes checks (rows.symm ▸ boundary)

#print axioms root_possible
#print axioms boundary_refuted

end CoverForty.SixPacking
