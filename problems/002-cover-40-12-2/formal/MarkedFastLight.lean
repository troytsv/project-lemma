import MarkedPrice
import TripleLight

/-! A triple pair restricts either differing coordinate in any low prefix. -/
namespace CoverForty.SixPacking

open Finset Incidence SmallCore

private theorem prefix_filter_count (B : Blocks) (U : Finset Point)
    (test : Mask → Prop) [DecidablePred test] :
    ((prefixRows B U).filter test).card = (U.filter fun x => test (row B x)).card := by
  rw [prefixRows,Multiset.filter_map,Multiset.card_map]
  rfl

theorem light_prefix {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {U : Finset Point} (lo : U ⊆ low B)
    {S : Mask} {a b : Block} (ab : a ≠ b) (three : S.card = 3)
    (hA : insert a S ∈ prefixRows B U) (hB : insert b S ∈ prefixRows B U)
    (two : 2 ≤ ((prefixRows B U).filter (fun T => S ⊆ T)).card) :
    (∀ T ∈ prefixRows B U, ¬ (a ∈ T ∧ b ∈ T)) ∧
    prefixLoad (prefixRows B U) a + 2 * ((prefixRows B U).filter (fun T => S ⊆ T)).card ≤ 8 ∧
    prefixLoad (prefixRows B U) b + 2 * ((prefixRows B U).filter (fun T => S ⊆ T)).card ≤ 8 := by
  let pivot := U.filter (fun x => S ⊆ row B x)
  rw [prefix_filter_count] at two ⊢
  obtain ⟨x,_,rx⟩ := Multiset.mem_map.mp hA
  obtain ⟨y,_,ry⟩ := Multiset.mem_map.mp hB
  obtain ⟨avoid,ba,bb⟩ := triple_light_column (fun i => (full i).le) cov ab rx ry three
    (P := pivot) (fun i hi z hz => by simpa [row] using (mem_filter.mp hz).2 hi) two
  have loads (i : Block) : prefixLoad (prefixRows B U) i ≤ (low B ∩ B i).card := by
    rw [prefixLoad,prefix_filter_count]
    exact card_le_card (fun x hx => mem_inter.mpr
      ⟨lo (mem_filter.mp hx).1,by simpa [row] using (mem_filter.mp hx).2⟩)
  refine ⟨?_,(Nat.add_le_add_right (loads a) _).trans ba,(Nat.add_le_add_right (loads b) _).trans bb⟩
  intro T hT both
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hT
  exact disjoint_left.mp avoid (lo hz) (mem_inter.mpr
    ⟨by simpa [row] using both.1,by simpa [row] using both.2⟩)

/-- Use the physical column cut on any submultiset of a realized packing. -/
theorem realized_light {d : ℕ} {codes : Fin d → ℕ} {F : Finset Mask}
    (real : Realized codes F) {P : Prefix} (inside : P ≤ base codes + F.val)
    {S : Mask} {a b : Block} (ab : a ≠ b) (three : S.card = 3)
    (hA : insert a S ∈ P) (hB : insert b S ∈ P)
    (two : 2 ≤ (P.filter (fun T => S ⊆ T)).card) :
    (∀ T ∈ P, ¬ (a ∈ T ∧ b ∈ T)) ∧
    prefixLoad P a + 2 * (P.filter (fun T => S ⊆ T)).card ≤ 8 ∧
    prefixLoad P b + 2 * (P.filter (fun T => S ⊆ T)).card ≤ 8 := by
  obtain ⟨B,full,cov,U,K,parts,sep,_,baseEq,f,one⟩ := real
  have eq := sample_prefix_eq sep f one
  rw [baseEq] at eq
  rw [← eq] at inside
  have piv := Multiset.card_le_card (Multiset.filter_le_filter (fun T : Mask => S ⊆ T) inside)
  obtain ⟨avoid,ba,bb⟩ := light_prefix full cov (le_of_eq parts) ab three
    (Multiset.mem_of_le inside hA) (Multiset.mem_of_le inside hB) (two.trans piv)
  have load (i : Block) : prefixLoad P i ≤ prefixLoad (prefixRows B (U ∪ K)) i :=
    Multiset.card_le_card (Multiset.filter_le_filter _ inside)
  exact ⟨fun T ht => avoid T (Multiset.mem_of_le inside ht),
    (Nat.add_le_add (load a) (Nat.mul_le_mul_left 2 piv)).trans ba,
    (Nat.add_le_add (load b) (Nat.mul_le_mul_left 2 piv)).trans bb⟩

#print axioms realized_light

open BranchPrice GradedPrice

def LightGood (xs : List ℕ) : Prop :=
  ∀ r ∈ xs, ∀ s ∈ xs, maskRank r = 4 → maskRank s = 4 → maskRank (r &&& s) = 3 →
    ∀ a b : Block, r.testBit a.val = true → s.testBit a.val = false →
      s.testBit b.val = true → r.testBit b.val = false →
    let n := (xs.filter fun t => maskRank ((r &&& s) &&& t) == 3).length
    (∀ t ∈ xs, ¬(t.testBit a.val = true ∧ t.testBit b.val = true)) ∧
      rawLoad xs a + 2*n ≤ 8 ∧ rawLoad xs b + 2*n ≤ 8

instance (xs : List ℕ) : Decidable (LightGood xs) := by
  unfold LightGood
  infer_instance

private theorem rawLoad_eq (xs : List ℕ) (i : Block) :
    rawLoad xs i = prefixLoad (rowsOfMasks xs) i := by
  induction xs with
  | nil => simp [rawLoad,prefixLoad,rowsOfMasks]
  | cons t xs ih =>
    unfold rawLoad prefixLoad rowsOfMasks at ih
    cases bit : t.testBit i.val <;>
      simp [rawLoad,prefixLoad,rowsOfMasks,bitUse,bit] at ih ⊢ <;> omega

private theorem light_count_eq (xs : List ℕ) {r s : ℕ} (hit : maskRank (r &&& s) = 3) :
    (xs.filter fun t => maskRank ((r &&& s) &&& t) == 3).length =
      ((rowsOfMasks xs).filter (fun T => maskRow (r &&& s) ⊆ T)).card := by
  have eq (t : ℕ) :
      maskRank ((r &&& s) &&& t) = 3 ↔ maskRow (r &&& s) ⊆ maskRow t := by
    rw [maskRank_eq,maskRow_and,← hit,maskRank_eq]
    constructor
    · intro h
      have eq := eq_of_subset_of_card_le (inter_subset_left (s₂ := maskRow t)) (le_of_eq h.symm)
      exact eq ▸ inter_subset_right
    · intro h
      rw [inter_eq_left.mpr h]
  induction xs with
  | nil => simp [rowsOfMasks]
  | cons t xs ih =>
    simp [rowsOfMasks] at ih
    by_cases h : maskRow (r &&& s) ⊆ maskRow t
    · simp [rowsOfMasks,h,(eq t).mpr h,← ih]
    · simp [rowsOfMasks,h,show maskRank ((r &&& s) &&& t) ≠ 3 from fun q => h ((eq t).mp q),← ih]

theorem lightGood_of_realized {d : ℕ} {codes : Fin d → ℕ} {F : Finset Mask}
    (real : Realized codes F) {xs : List ℕ} (sub : rowsOfMasks xs ≤ base codes + F.val) :
    LightGood xs := by
  intro r hr s hs r4 s4 meet a b ra sa sb rb
  let S := maskRow (r &&& s)
  have c3 : S.card = 3 := by simpa only [S,← maskRank_eq] using meet
  have sA : a ∉ maskRow s := by simp [sa]
  have rB : b ∉ maskRow r := by simp [rb]
  have ar : a ∈ maskRow r := (mem_maskRow _ _).mpr ra
  have bs : b ∈ maskRow s := (mem_maskRow _ _).mpr sb
  have ab : a ≠ b := fun h => rB (h ▸ ar)
  have seq : S = maskRow r ∩ maskRow s := maskRow_and r s
  have er : insert a S = maskRow r := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ar (by rw [seq]; exact inter_subset_left)
    · rw [card_insert_of_notMem (fun h => sA (mem_inter.mp (seq ▸ h)).2),
        c3,← maskRank_eq,r4]
  have es : insert b S = maskRow s := by
    apply eq_of_subset_of_card_le
    · exact insert_subset bs (by rw [seq]; exact inter_subset_right)
    · rw [card_insert_of_notMem (fun h => rB (mem_inter.mp (seq ▸ h)).1),
        c3,← maskRank_eq,s4]
  have memRow (t : ℕ) (ht : t ∈ xs) : maskRow t ∈ rowsOfMasks xs := by
    simpa only [rowsOfMasks,Multiset.mem_coe] using List.mem_map_of_mem (f := maskRow) ht
  have hA : insert a S ∈ rowsOfMasks xs := er.symm ▸ memRow r hr
  have hB : insert b S ∈ rowsOfMasks xs := es.symm ▸ memRow s hs
  have cardP : 2 ≤ ((rowsOfMasks xs).filter (fun T => S ⊆ T)).card := by
    have distinct : insert a S ≠ insert b S := fun h => sA (by rw [← es,← h]; simp)
    let Q := (rowsOfMasks xs).filter (fun T => S ⊆ T)
    have incl : ({insert a S,insert b S} : Finset Mask) ⊆ Q.toFinset := by
      intro T ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hA,subset_insert _ _⟩)
      · exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hB,subset_insert _ _⟩)
    simpa [card_pair distinct] using (card_le_card incl).trans Q.toFinset_card_le
  obtain ⟨avoid,left,right⟩ := realized_light real sub ab c3 hA hB cardP
  simp only [light_count_eq xs meet,rawLoad_eq]
  exact ⟨fun t ht both => avoid _ (memRow t ht)
    ⟨(mem_maskRow _ _).mpr both.1,(mem_maskRow _ _).mpr both.2⟩,left,right⟩

#print axioms lightGood_of_realized

open FivePacking (support)

theorem state_off_column_price {d : ℕ} {codes : Fin d → ℕ}
    {target : ℕ} {chosen live : List ℕ} (state : State codes target chosen live)
    (i : Block) (T : Mask) (known : T ∈ base codes + (support chosen).val) (threshold : ℕ) :
    (target - (support chosen).card -
      min (12 - prefixLoad (base codes + (support chosen).val) i)
        ((support live).filter (fun S => i ∈ S)).card) * threshold ≤
    protectedRoom (base codes + (support chosen).val) T +
      ∑ S ∈ (support live).filter (fun S => i ∉ S), (threshold - rowExcess T S) := by
  obtain ⟨F,real,sub,domain,goal⟩ := state
  let C := support chosen
  let U := F \ C
  let On := U.filter (fun S => i ∈ S)
  let Off := U.filter (fun S => i ∉ S)
  have ui : U ⊆ support live := fun S hS =>
    (mem_union.mp (domain (mem_sdiff.mp hS).1)).resolve_left (mem_sdiff.mp hS).2
  have incl := add_le_add_right (val_le_iff.mpr sub) (base codes)
  have full := realized_good codes real
  have onPool : On.card ≤ ((support live).filter (fun S => i ∈ S)).card :=
    card_le_card (filter_subset_filter _ ui)
  have offPool : Off ⊆ (support live).filter (fun S => i ∉ S) := filter_subset_filter _ ui
  have count : On.card + Off.card = U.card := card_filter_add_card_filter_not (fun S => i ∈ S)
  have card : U.card + C.card = F.card := card_sdiff_add_card_eq_card sub
  have valU : U.val + C.val = F.val := by
    have separate : Disjoint U C := disjoint_sdiff.symm
    rw [Multiset.add_eq_union_iff_disjoint.mpr (disjoint_val.mpr separate),← union_val]
    exact congrArg Finset.val (sdiff_union_of_subset sub)
  have load : prefixLoad (base codes + C.val) i + On.card = prefixLoad (base codes + F.val) i := by
    have eq := congrArg (fun p : Prefix => (p.filter (fun S => i ∈ S)).card) valU
    simp only [Multiset.filter_add,Multiset.card_add] at eq
    simp only [← filter_val,card_val] at eq
    simp only [prefixLoad,Multiset.filter_add,Multiset.card_add,On,← filter_val,card_val]
    omega
  have onRoom : On.card ≤ 12 - prefixLoad (base codes + C.val) i := by
    have := full.2.2.2 i
    omega
  have rowOK := full.1 T (Multiset.mem_toFinset.mpr (Multiset.mem_of_le incl known))
  have costs (H : Finset Mask) : prefixCharge (base codes + H.val) T =
      prefixCharge (base codes) T + ∑ S ∈ H, rowExcess T S := by
    simp only [prefixCharge,Multiset.map_add,Multiset.sum_add,Finset.sum]
  have splitCost : (∑ S ∈ U, rowExcess T S) + (∑ S ∈ C, rowExcess T S) =
      ∑ S ∈ F, rowExcess T S := sum_sdiff sub
  rw [costs] at rowOK
  have offCost : ∑ S ∈ Off, rowExcess T S ≤ ∑ S ∈ U, rowExcess T S :=
    sum_le_sum_of_subset (filter_subset (fun S => i ∉ S) U)
  have within : ∑ S ∈ Off, rowExcess T S ≤ protectedRoom (base codes + C.val) T := by
    rw [protectedRoom,costs]
    omega
  have minOn := le_min onRoom onPool
  have cardOff : target - C.card -
      min (12 - prefixLoad (base codes + C.val) i)
        ((support live).filter (fun S => i ∈ S)).card ≤ Off.card := by omega
  exact (Nat.mul_le_mul_right threshold cardOff).trans
    (threshold_price offPool (rowExcess T) threshold _ within)

#print axioms state_off_column_price

theorem lightGood_of_state {d : ℕ} {codes : Fin d → ℕ} {target : ℕ}
    {chosen live : List ℕ} (state : State codes target chosen live)
    (unique : (chosen.map maskRow).Nodup) : LightGood (baseCodes codes ++ chosen) := by
  obtain ⟨F,real,sub,_,_⟩ := state
  apply lightGood_of_realized real
  have eq : rowsOfMasks (baseCodes codes ++ chosen) = base codes + (support chosen).val := by
    simp only [base,rowsOfMasks,support,List.map_append]
    rw [← List.dedup_eq_self.mpr unique]
    simp
  rw [eq]
  exact add_le_add_right (val_le_iff.mpr sub) _

abbrev markedFastCore1 : Fin 4 → ℕ := ![113,897,1170,7169]

set_option maxRecDepth 25000 in
theorem markedFastCore1_light_exclusion {m : ℕ} {live : List ℕ}
    (bad : m ∈ [99,771,6147,29,141,1037,2194,4242,1298,1554,1186,1218,1172,1176]) :
    ¬ State markedFastCore1 12 [m,15] live := by
  have witness : ∀ r ∈ ([99,771,6147,29,141,1037,2194,4242,1298,1554,1186,1218,1172,1176] : List ℕ),
      ([r,15].map maskRow).Nodup ∧ ¬ LightGood (baseCodes markedFastCore1 ++ [r,15]) := by decide
  obtain ⟨unique,violates⟩ := witness m bad
  intro state
  exact violates (lightGood_of_state state unique)

#print axioms markedFastCore1_light_exclusion

set_option maxRecDepth 25000 in
/-- The four disjoint petals require all four positions of an off-center mask.
Consequently all eligible masks using coordinates 13 or 14 contain the center. -/
theorem markedFastCore1_high_mask_center :
    ∀ m ∈ chooseMasks (List.finRange 15) 4, 8192 ≤ m →
      (∀ r ∈ ([15,113,897,7169] : List ℕ), r &&& m ≠ 0) →
      m.testBit 0 = true := by decide

/-- Exclude the entire branch whose unmarked singletons use a coordinate
outside the four petals, independently of the overlap with the transversal. -/
theorem markedFastCore1_high_branch {live : List ℕ}
    (pool : ∀ m ∈ live, m ∈ chooseMasks (List.finRange 15) 4 ∧ 8192 ≤ m ∧
      ∀ r ∈ ([15,113,897,7169] : List ℕ), r &&& m ≠ 0) :
    ¬ State markedFastCore1 12 [15] live := by
  rintro ⟨F,real,_,inside,size⟩
  have each : ∀ T ∈ F, (0 : Block) ∈ T := by
    intro T hT
    have h : T ∈ support (15 :: live) := by
      have h := inside hT
      rwa [support, List.map_cons, List.toFinset_cons, ← singleton_union]
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    rcases List.mem_cons.mp hm with rfl | tail
    · decide
    · obtain ⟨enumerated,large,hits⟩ := pool m tail
      exact (mem_maskRow m 0).mpr (markedFastCore1_high_mask_center m enumerated large hits)
  have all : F.filter (fun T => (0 : Block) ∈ T) = F := filter_eq_self.mpr each
  have load := (realized_good markedFastCore1 real).2.2.2 0
  have baseLoad : prefixLoad (base markedFastCore1) 0 = 6 := by decide
  rw [prefixLoad,Multiset.filter_add,Multiset.card_add,← filter_val,all,card_val,
    ← prefixLoad,baseLoad] at load
  omega

#print axioms markedFastCore1_high_branch

/-- Remove live masks by checking a triple-column contradiction against the chosen prefix. -/
theorem trim_light {d : ℕ} {codes : Fin d → ℕ} {target : ℕ}
    {chosen live kept : List ℕ} (state : State codes target chosen live)
    (check : ∀ m ∈ live, m ∈ kept ∨
      ((m :: chosen).map maskRow).Nodup ∧ ¬ LightGood (baseCodes codes ++ m :: chosen)) :
    State codes target chosen kept := by
  obtain ⟨F,real,sub,inside,size⟩ := state
  refine ⟨F,real,sub,?_,size⟩
  intro T ht
  rcases mem_union.mp (inside ht) with old | candidate
  · exact mem_union_left _ old
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp candidate)
  rcases check m hm with ok | fails
  · exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem ok))
  · have sub' : support (m :: chosen) ⊆ F := by
      rw [FivePacking.support_cons]
      exact insert_subset ht sub
    have state' : State codes target (m :: chosen) live := by
      refine ⟨F,real,sub',inside.trans (union_subset_union ?_ Subset.rfl),size⟩
      rw [FivePacking.support_cons]
      exact subset_insert _ _
    exact (fails.2 (lightGood_of_state state' fails.1)).elim

#print axioms trim_light
end CoverForty.SixPacking
