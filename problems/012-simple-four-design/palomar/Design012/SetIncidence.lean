module

public import Design012.Physical
public import Design012.SubsetRows
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace Design13

def decode (m : Nat) : Finset (Fin 13) := Finset.univ.filter (fun i => m.testBit i.val)

@[simp] theorem mem_decode (i : Fin 13) (m : Nat) : i ∈ decode m ↔ m.testBit i.val = true := by
  simp [decode]

theorem card_decode (m : Nat) : (decode m).card = weight13 m := by
  let e : Fin 13 ↪ Nat := ⟨Fin.val, Fin.val_injective⟩
  have he : (decode m).map e = ((List.range 13).filter m.testBit).toFinset := by
    ext x
    simp only [Finset.mem_map, mem_decode, List.mem_toFinset, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.isLt, hi⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨x, hx⟩, h, rfl⟩
  have hc := congrArg Finset.card he
  rw [Finset.card_map, List.toFinset_card_of_nodup ((List.nodup_range (n:=13)).filter _)] at hc
  exact hc

theorem decode_inj {m n : Nat} (hm : m < 8192) (hn : n < 8192) (h : decode m = decode n) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 13
  · have he := Finset.ext_iff.mp h (⟨i, hi⟩ : Fin 13)
    simpa using he
  · have hpow : 8192 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 ≤ i)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hpow), Nat.testBit_lt_two_pow (lt_of_lt_of_le hn hpow)]

theorem decode_subset {q m : Nat} (h : m &&& q = q) : decode q ⊆ decode m := by
  intro i hi
  have hbit := congrArg (fun x : Nat => x.testBit i.val) h
  simp only [Nat.testBit_and] at hbit
  apply (mem_decode i m).mpr
  simpa [(mem_decode i q).mp hi] using hbit

def IsFourBlockDesign {α : Type*} [DecidableEq α] (D : Finset (Finset α)) : Prop :=
  (∀ B ∈ D, B.card = 6) ∧ ∀ Q : Finset α, Q.card = 4 → (D.filter (Q ⊆ ·)).card = 6

private theorem sum_bool_filter {α : Type*} (f : α → Bool) (xs : List α) :
    (xs.map (fun x => (f x).toNat)).sum = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h, ih, Nat.add_comm]

theorem mask_design (D : Finset (Finset (Fin 13))) (hd : IsFourBlockDesign D) :
    FourDesign (fun q => decide (decode q.val ∈ D)) := by
  intro q hq hfour
  have hw : weight13 q = 4 := hfour
  have h := good_physical_row q hq
  simp only [goodRow, hw, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨hlen, hnodup⟩, hblocks⟩ := h
  let L := (completions q).map decode
  have hL : L.Nodup := by
    exact hnodup.map_on (fun m hm n hn hmn => decode_inj (hblocks m hm).1.1 (hblocks n hn).1.1 hmn)
  have hsub : L.toFinset ⊆ ((Finset.univ : Finset (Fin 13)).powersetCard 6).filter (decode q ⊆ ·) := by
    intro B hB
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
    have h := hblocks m hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (card_decode _).trans h.1.2⟩,
      decode_subset h.2⟩
  have hcardQ : (decode q).card = 4 := (card_decode q).trans hw
  have hset := Finset.eq_of_subset_of_card_le hsub (by
    rw [List.toFinset_card_of_nodup hL, Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (by omega), hcardQ]
    simp only [L, List.length_map, hlen, Finset.card_univ, Fintype.card_fin]
    decide )
  have hfilter : L.toFinset.filter (· ∈ D) = D.filter (decode q ⊆ ·) := by
    rw [hset]
    ext B
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hd.1 _ h.1, h.2⟩, h.1⟩⟩
  have hs : ((completions q).map (fun m => (decide (decode (pointSet m).val ∈ D)).toNat)).sum =
      (L.map (fun x => (decide (x ∈ D)).toNat)).sum := by
    apply congrArg List.sum
    simp only [L, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro m hm
    simp [pointSet, Nat.mod_eq_of_lt (hblocks m hm).1.1]
  rw [hs, sum_bool_filter, ← List.toFinset_card_of_nodup (hL.filter _), List.toFinset_filter]
  simpa [hfilter] using hd.2 _ hcardQ

end Design13
