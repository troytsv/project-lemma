import Price

namespace Design16.LeePrefix
open Finset

def priceDecode (m : Nat) : Block := univ.filter (fun i => m.testBit i.val)

@[simp] theorem mem_priceDecode (i : Fin 15) (m : Nat) :
    i ∈ priceDecode m ↔ m.testBit i.val = true := by simp [priceDecode]

theorem priceDecode_or (m n : Nat) :
    priceDecode (m ||| n) = priceDecode m ∪ priceDecode n := by
  ext i
  simp [Bool.or_eq_true]

theorem priceDecode_and (m n : Nat) :
    priceDecode (m &&& n) = priceDecode m ∩ priceDecode n := by
  ext i
  simp [Bool.and_eq_true]

theorem priceDecode_pow (i : Fin 15) : priceDecode (2^i.val) = {i} := by
  ext z
  simp [Nat.testBit_two_pow, Fin.ext_iff, eq_comm]

theorem priceDecode_has (_b : Block) : ∃ m < 32768, priceDecode m = _b := by
  induction _b using Finset.induction_on with
  | empty => exact ⟨0, by decide, by decide⟩
  | insert a b _ ih =>
    rcases ih with ⟨m, hm, h⟩
    have hpow : 2 ^ a.val < 2 ^ (15 : Nat) := Nat.pow_lt_pow_right (by decide) a.isLt
    exact ⟨2^a.val ||| m, Nat.bitwise_lt_two_pow hpow hm, by
      rw [priceDecode_or, priceDecode_pow, h, singleton_union]⟩

theorem priceDecode_subset (q m : Nat) (hq : q < 32768) :
    priceDecode q ⊆ priceDecode m ↔ q &&& m = q := by
  constructor
  · intro sub
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases h : i < 15
    · cases hi : q.testBit i
      · simp
      · have hz : (⟨i,h⟩ : Fin 15) ∈ priceDecode q := by simpa using hi
        have hm := (mem_priceDecode _ _).mp (sub hz)
        simp [hm]
    · have hh : 15 ≤ i := by omega
      have bound : 32768 ≤ 2^i := Nat.pow_le_pow_right (n := 2) (by decide) hh
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hq bound)]
      simp
  · intro eq i h
    have z := congrArg (fun n : Nat => n.testBit i.val) eq
    rw [Nat.testBit_and, (mem_priceDecode _ _).mp h] at z
    exact (mem_priceDecode _ _).mpr (by simpa using z)

def maskTerms : List (Nat × Int) := [(1,-11), (3,5), (5,-4), (17,-7), (33,-7), (65,5), (129,5), (513,-4), (4097,5), (18,-10), (34,-10), (258,-8), (514,-7), (4098,2), (20,4), (36,4), (516,-16), (1028,14), (2052,14), (4100,-7), (72,5), (136,5), (264,-4), (1032,-3), (2056,-3), (4104,-8), (8200,4), (16392,4), (48,-1), (528,4), (1040,21), (2064,21), (4112,-10), (8208,21), (16400,21), (544,4), (1056,21), (2080,21), (4128,-10), (8224,21), (16416,21), (192,1), (320,5), (1088,-11), (2112,-11), (8256,-11), (16448,-11), (384,5), (1152,-11), (2176,-11), (8320,-11), (16512,-11), (1280,4), (2304,4), (8448,-3), (16640,-3), (1536,1), (2560,1), (4608,1), (8704,14), (16896,14), (3072,-11), (9216,20), (17408,20), (10240,20), (18432,20), (24576,-11), (517,10), (518,5), (4114,1), (4130,1), (1044,-19), (2068,-19), (1060,-19), (2084,-19), (1284,-14), (2308,-14), (4612,5), (8712,-14), (16904,-14), (3080,-8), (9224,-9), (17416,-9), (10248,-9), (18440,-9), (8720,-19), (16912,-19), (3088,1), (9232,-37), (17424,-37), (10256,-37), (18448,-37), (8736,-19), (16928,-19), (9248,-37), (17440,-37), (10272,-37), (18464,-37), (24608,1), (9472,-9), (17664,-9), (10496,-9), (18688,-9), (24832,-8), (11264,13), (19456,13), (25600,13), (26624,13)]

def maskScore (m : Nat) : Int :=
  (maskTerms.map fun (q,z) => if q &&& m = q then z else 0).sum

set_option cbv.warning false
set_option cbv.maxSteps 5000000
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

theorem mask_terms_valid : ∀ p ∈ maskTerms, p.1 < 32768 := by decide_cbv
theorem mask_terms_agree : maskTerms.map (fun (m,z) => (priceDecode m,z)) = priceTerms := by decide_cbv

theorem mask_score_agree (m : Nat) : columnPrice (priceDecode m) = maskScore m := by
  unfold columnPrice maskScore
  rw [← mask_terms_agree, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨q,z⟩
  have h := mask_terms_valid (q,z) hp
  simp [priceDecode_subset q m h]

def priceCount (m : Nat) : Nat := (List.finRange 15).countP (fun i => m.testBit i.val)

theorem price_count_agree (m : Nat) : (priceDecode m).card = priceCount m := by
  simp only [priceCount, List.countP_eq_length_filter]
  rfl

def priceCheck (m : Nat) : Bool :=
  decide (priceCount m = 6) &&
  [4032,28679,504,7683,24780].all (fun a => let c := priceCount (a &&& m); decide (c = 2 ∨ c = 3)) &&
  [63,4913].all (fun a => let c := priceCount (a &&& m); decide (c = 0 ∨ c = 2 ∨ c = 3)) &&
  [7,56,49,448,3584,4099,24580,200,304,4609].all (fun a => decide (a &&& m ≠ a))

private theorem mask_A : priceDecode 63 = A := by decide
private theorem mask_B : priceDecode 4032 = B := by decide
private theorem mask_C : priceDecode 28679 = C := by decide
private theorem mask_D : priceDecode 504 = D := by decide
private theorem mask_E : priceDecode 7683 = E := by decide
private theorem mask_F : priceDecode 24780 = F := by decide
private theorem mask_G : priceDecode 4913 = G := by decide

private theorem no_saturated {m q : ℕ} {a b : Block} (hm : priceDecode q = a ∩ b)
    (hcard : (a ∩ b).card = 3) (h : (a ∩ b ∩ priceDecode m).card ≤ 2) :
    q &&& m ≠ q := by
  intro eq
  have z := congrArg priceDecode eq
  rw [priceDecode_and, hm] at z
  rw [z,hcard] at h
  omega

theorem mask_eligible (m : Nat) (hc : (priceDecode m).card = 6)
    (he : priceEligible (priceDecode m)) : priceCheck m = true := by
  have size : priceCount m = 6 := (price_count_agree m).symm.trans hc
  rcases he with ⟨mid,ends,sat⟩
  have hA : priceCount (63 &&& m) = 0 ∨ priceCount (63 &&& m) = 2 ∨ priceCount (63 &&& m) = 3 := by
    simpa only [← price_count_agree, priceDecode_and, mask_A] using ends A (by simp)
  have hB : priceCount (4032 &&& m) = 2 ∨ priceCount (4032 &&& m) = 3 := by
    simpa only [← price_count_agree, priceDecode_and, mask_B] using mid B (by simp)
  have hC : priceCount (28679 &&& m) = 2 ∨ priceCount (28679 &&& m) = 3 := by
    simpa only [← price_count_agree, priceDecode_and, mask_C] using mid C (by simp)
  have hD : priceCount (504 &&& m) = 2 ∨ priceCount (504 &&& m) = 3 := by
    simpa only [← price_count_agree, priceDecode_and, mask_D] using mid D (by simp)
  have hE : priceCount (7683 &&& m) = 2 ∨ priceCount (7683 &&& m) = 3 := by
    simpa only [← price_count_agree, priceDecode_and, mask_E] using mid E (by simp)
  have hF : priceCount (24780 &&& m) = 2 ∨ priceCount (24780 &&& m) = 3 := by
    simpa only [← price_count_agree, priceDecode_and, mask_F] using mid F (by simp)
  have hG : priceCount (4913 &&& m) = 0 ∨ priceCount (4913 &&& m) = 2 ∨ priceCount (4913 &&& m) = 3 := by
    simpa only [← price_count_agree, priceDecode_and, mask_G] using ends G (by simp)
  have hs7 : 7 &&& m ≠ 7 := by
    have h := sat A (by simp) C (by simp)
    exact no_saturated (by decide : priceDecode 7 = A ∩ C) (by decide)
      (h.resolve_left (by decide))
  have hs56 : 56 &&& m ≠ 56 := by
    have h := sat A (by simp) D (by simp)
    exact no_saturated (by decide : priceDecode 56 = A ∩ D) (by decide)
      (h.resolve_left (by decide))
  have hs49 : 49 &&& m ≠ 49 := by
    have h := sat A (by simp) G (by simp)
    exact no_saturated (by decide : priceDecode 49 = A ∩ G) (by decide)
      (h.resolve_left (by decide))
  have hs448 : 448 &&& m ≠ 448 := by
    have h := sat B (by simp) D (by simp)
    exact no_saturated (by decide : priceDecode 448 = B ∩ D) (by decide)
      (h.resolve_left (by decide))
  have hs3584 : 3584 &&& m ≠ 3584 := by
    have h := sat B (by simp) E (by simp)
    exact no_saturated (by decide : priceDecode 3584 = B ∩ E) (by decide)
      (h.resolve_left (by decide))
  have hs4099 : 4099 &&& m ≠ 4099 := by
    have h := sat C (by simp) E (by simp)
    exact no_saturated (by decide : priceDecode 4099 = C ∩ E) (by decide)
      (h.resolve_left (by decide))
  have hs24580 : 24580 &&& m ≠ 24580 := by
    have h := sat C (by simp) F (by simp)
    exact no_saturated (by decide : priceDecode 24580 = C ∩ F) (by decide)
      (h.resolve_left (by decide))
  have hs200 : 200 &&& m ≠ 200 := by
    have h := sat D (by simp) F (by simp)
    exact no_saturated (by decide : priceDecode 200 = D ∩ F) (by decide)
      (h.resolve_left (by decide))
  have hs304 : 304 &&& m ≠ 304 := by
    have h := sat D (by simp) G (by simp)
    exact no_saturated (by decide : priceDecode 304 = D ∩ G) (by decide)
      (h.resolve_left (by decide))
  have hs4609 : 4609 &&& m ≠ 4609 := by
    have h := sat E (by simp) G (by simp)
    exact no_saturated (by decide : priceDecode 4609 = E ∩ G) (by decide)
      (h.resolve_left (by decide))
  simp [priceCheck, size, hA, hB, hC, hD, hE, hF, hG, hs7, hs56, hs49, hs448, hs3584, hs4099, hs24580, hs200, hs304, hs4609]

def priceChunk (start : Nat) : Prop :=
  ∀ i : Fin 512, priceCheck (start + i.val) = true → maskScore (start + i.val) ≤ -13

private theorem priceChunk_00 : priceChunk 0 := by unfold priceChunk; decide
private theorem priceChunk_01 : priceChunk 512 := by unfold priceChunk; decide
private theorem priceChunk_02 : priceChunk 1024 := by unfold priceChunk; decide
private theorem priceChunk_03 : priceChunk 1536 := by unfold priceChunk; decide
private theorem priceChunk_04 : priceChunk 2048 := by unfold priceChunk; decide
private theorem priceChunk_05 : priceChunk 2560 := by unfold priceChunk; decide
private theorem priceChunk_06 : priceChunk 3072 := by unfold priceChunk; decide
private theorem priceChunk_07 : priceChunk 3584 := by unfold priceChunk; decide
private theorem priceChunk_08 : priceChunk 4096 := by unfold priceChunk; decide
private theorem priceChunk_09 : priceChunk 4608 := by unfold priceChunk; decide
private theorem priceChunk_10 : priceChunk 5120 := by unfold priceChunk; decide
private theorem priceChunk_11 : priceChunk 5632 := by unfold priceChunk; decide
private theorem priceChunk_12 : priceChunk 6144 := by unfold priceChunk; decide
private theorem priceChunk_13 : priceChunk 6656 := by unfold priceChunk; decide
private theorem priceChunk_14 : priceChunk 7168 := by unfold priceChunk; decide
private theorem priceChunk_15 : priceChunk 7680 := by unfold priceChunk; decide
private theorem priceChunk_16 : priceChunk 8192 := by unfold priceChunk; decide
private theorem priceChunk_17 : priceChunk 8704 := by unfold priceChunk; decide
private theorem priceChunk_18 : priceChunk 9216 := by unfold priceChunk; decide
private theorem priceChunk_19 : priceChunk 9728 := by unfold priceChunk; decide
private theorem priceChunk_20 : priceChunk 10240 := by unfold priceChunk; decide
private theorem priceChunk_21 : priceChunk 10752 := by unfold priceChunk; decide
private theorem priceChunk_22 : priceChunk 11264 := by unfold priceChunk; decide
private theorem priceChunk_23 : priceChunk 11776 := by unfold priceChunk; decide
private theorem priceChunk_24 : priceChunk 12288 := by unfold priceChunk; decide
private theorem priceChunk_25 : priceChunk 12800 := by unfold priceChunk; decide
private theorem priceChunk_26 : priceChunk 13312 := by unfold priceChunk; decide
private theorem priceChunk_27 : priceChunk 13824 := by unfold priceChunk; decide
private theorem priceChunk_28 : priceChunk 14336 := by unfold priceChunk; decide
private theorem priceChunk_29 : priceChunk 14848 := by unfold priceChunk; decide
private theorem priceChunk_30 : priceChunk 15360 := by unfold priceChunk; decide
private theorem priceChunk_31 : priceChunk 15872 := by unfold priceChunk; decide
private theorem priceChunk_32 : priceChunk 16384 := by unfold priceChunk; decide
private theorem priceChunk_33 : priceChunk 16896 := by unfold priceChunk; decide
private theorem priceChunk_34 : priceChunk 17408 := by unfold priceChunk; decide
private theorem priceChunk_35 : priceChunk 17920 := by unfold priceChunk; decide
private theorem priceChunk_36 : priceChunk 18432 := by unfold priceChunk; decide
private theorem priceChunk_37 : priceChunk 18944 := by unfold priceChunk; decide
private theorem priceChunk_38 : priceChunk 19456 := by unfold priceChunk; decide
private theorem priceChunk_39 : priceChunk 19968 := by unfold priceChunk; decide
private theorem priceChunk_40 : priceChunk 20480 := by unfold priceChunk; decide
private theorem priceChunk_41 : priceChunk 20992 := by unfold priceChunk; decide
private theorem priceChunk_42 : priceChunk 21504 := by unfold priceChunk; decide
private theorem priceChunk_43 : priceChunk 22016 := by unfold priceChunk; decide
private theorem priceChunk_44 : priceChunk 22528 := by unfold priceChunk; decide
private theorem priceChunk_45 : priceChunk 23040 := by unfold priceChunk; decide
private theorem priceChunk_46 : priceChunk 23552 := by unfold priceChunk; decide
private theorem priceChunk_47 : priceChunk 24064 := by unfold priceChunk; decide
private theorem priceChunk_48 : priceChunk 24576 := by unfold priceChunk; decide
private theorem priceChunk_49 : priceChunk 25088 := by unfold priceChunk; decide
private theorem priceChunk_50 : priceChunk 25600 := by unfold priceChunk; decide
private theorem priceChunk_51 : priceChunk 26112 := by unfold priceChunk; decide
private theorem priceChunk_52 : priceChunk 26624 := by unfold priceChunk; decide
private theorem priceChunk_53 : priceChunk 27136 := by unfold priceChunk; decide
private theorem priceChunk_54 : priceChunk 27648 := by unfold priceChunk; decide
private theorem priceChunk_55 : priceChunk 28160 := by unfold priceChunk; decide
private theorem priceChunk_56 : priceChunk 28672 := by unfold priceChunk; decide
private theorem priceChunk_57 : priceChunk 29184 := by unfold priceChunk; decide
private theorem priceChunk_58 : priceChunk 29696 := by unfold priceChunk; decide
private theorem priceChunk_59 : priceChunk 30208 := by unfold priceChunk; decide
private theorem priceChunk_60 : priceChunk 30720 := by unfold priceChunk; decide
private theorem priceChunk_61 : priceChunk 31232 := by unfold priceChunk; decide
private theorem priceChunk_62 : priceChunk 31744 := by unfold priceChunk; decide
private theorem priceChunk_63 : priceChunk 32256 := by unfold priceChunk; decide

private theorem everyPriceChunk (i : ℕ) (hi : i < 64) : priceChunk (i * 512) := by
  interval_cases i
  · exact priceChunk_00
  · exact priceChunk_01
  · exact priceChunk_02
  · exact priceChunk_03
  · exact priceChunk_04
  · exact priceChunk_05
  · exact priceChunk_06
  · exact priceChunk_07
  · exact priceChunk_08
  · exact priceChunk_09
  · exact priceChunk_10
  · exact priceChunk_11
  · exact priceChunk_12
  · exact priceChunk_13
  · exact priceChunk_14
  · exact priceChunk_15
  · exact priceChunk_16
  · exact priceChunk_17
  · exact priceChunk_18
  · exact priceChunk_19
  · exact priceChunk_20
  · exact priceChunk_21
  · exact priceChunk_22
  · exact priceChunk_23
  · exact priceChunk_24
  · exact priceChunk_25
  · exact priceChunk_26
  · exact priceChunk_27
  · exact priceChunk_28
  · exact priceChunk_29
  · exact priceChunk_30
  · exact priceChunk_31
  · exact priceChunk_32
  · exact priceChunk_33
  · exact priceChunk_34
  · exact priceChunk_35
  · exact priceChunk_36
  · exact priceChunk_37
  · exact priceChunk_38
  · exact priceChunk_39
  · exact priceChunk_40
  · exact priceChunk_41
  · exact priceChunk_42
  · exact priceChunk_43
  · exact priceChunk_44
  · exact priceChunk_45
  · exact priceChunk_46
  · exact priceChunk_47
  · exact priceChunk_48
  · exact priceChunk_49
  · exact priceChunk_50
  · exact priceChunk_51
  · exact priceChunk_52
  · exact priceChunk_53
  · exact priceChunk_54
  · exact priceChunk_55
  · exact priceChunk_56
  · exact priceChunk_57
  · exact priceChunk_58
  · exact priceChunk_59
  · exact priceChunk_60
  · exact priceChunk_61
  · exact priceChunk_62
  · exact priceChunk_63

theorem column_price_le (b : Block) (hb : b.card = 6) (he : priceEligible b) :
    columnPrice b ≤ -13 := by
  rcases priceDecode_has b with ⟨m,hm,rfl⟩
  rw [mask_score_agree]
  have ch : m / 512 < 64 := by omega
  let j : Fin 512 := ⟨m % 512, by omega⟩
  have decomp : m / 512 * 512 + j.val = m := by dsimp [j]; omega
  have q := everyPriceChunk (m / 512) ch j
  simpa only [decomp] using q (by rw [decomp]; exact mask_eligible m hb he)

end Design16.LeePrefix
