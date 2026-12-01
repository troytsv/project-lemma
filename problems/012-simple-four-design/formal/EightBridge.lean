import EightMask
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace Design13.Links
open Finset
open Mask
private def support (m : Nat) :=
  (List.range 256).toFinset.filter (fun j => m.testBit j)

private theorem support_inj {m n : Nat} (hm : m < 2^256) (hn : n < 2^256)
    (he : support m = support n) : m=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 256
  · have h := Finset.ext_iff.mp he i
    simpa [support, hi] using h
  · have hpow : 2^256 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hpow), Nat.testBit_lt_two_pow (lt_of_lt_of_le hn hpow)]

private theorem clearance (m : Nat) (h : 0 < m) (hm : m < 2^256) :
    (support (clear m)).card < (support m).card := by
  have less : clear m < m := lt_of_le_of_lt (Nat.and_le_right) (by omega : m-1 < m)
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,fun e => (Nat.ne_of_lt less) (support_inj (less.trans hm) hm e)⟩
  intro i hi
  simpa only [support,mem_filter,List.mem_toFinset,List.mem_range,clear,Nat.testBit_and,Bool.and_eq_true] using
    (show i < 256 ∧ m.testBit i = true from by
      simp only [support,mem_filter,List.mem_toFinset,List.mem_range,clear,Nat.testBit_and,Bool.and_eq_true] at hi
      exact ⟨hi.1,hi.2.1⟩)

private theorem enough_card (m : Nat) (hm : m < 2^256) (he : enough m = true) :
    6 ≤ (support m).card := by
  let c := clear
  have le (x : Nat) : c x ≤ x := Nat.and_le_left
  have lower : 0 < c (c (c (c (c m)))) := by simpa [c,enough] using he
  have mono1 := le m
  have mono2 := le (c m)
  have mono3 := le (c (c m))
  have mono4 := le (c (c (c m)))
  have mono5 := le (c (c (c (c m))))
  have e0 := clearance m (by omega) hm
  have e1 := clearance (c m) (by omega) (by omega)
  have e2 := clearance (c (c m)) (by omega) (by omega)
  have e3 := clearance (c (c (c m))) (by omega) (by omega)
  have e4 := clearance (c (c (c (c m)))) (by omega) (by omega)
  let z := c (c (c (c (c m))))
  have zn : (support z).Nonempty := by
    by_contra hh
    have hz := Finset.not_nonempty_iff_eq_empty.mp hh
    have hzero := support_inj (m:=z) (n:=0) (by dsimp [z]; omega) (by decide) (by simpa [support] using hz)
    exact (Nat.ne_of_gt lower) hzero
  have e5 := Finset.card_pos.mpr zn
  change (support (c m)).card < _ at e0
  change (support (c (c m))).card < _ at e1
  change (support (c (c (c m)))).card < _ at e2
  change (support (c (c (c (c m))))).card < _ at e3
  change (support z).card < _ at e4
  omega

private def finalMask (sel : Nat × Nat → Bool) : List (Nat × Nat) → Nat → Nat
  | [], m => m
  | row::rs, m => finalMask sel rs (if sel row then m &&& row.2 else m)

private theorem check_sound (sel : Nat × Nat → Bool) (rs : List (Nat × Nat)) (r m : Nat)
    (hc : check rs r m = true) (hn : (rs.filter sel).length ≤ r) : enough (finalMask sel rs m) = true := by
  induction rs generalizing r m with
  | nil => exact hc
  | cons a as ih =>
    cases h : sel a with
    | false =>
      simp only [finalMask, h, Bool.false_eq_true, ↓reduceIte]
      cases r with
      | zero =>
        have hall : ∀ a ∈ as, sel a = false := by
          simpa [h] using hn
        have hz {ys : List (Nat × Nat)} (ha : ∀ a ∈ ys, sel a = false) (x : Nat) :
            finalMask sel ys x = x := by
          induction ys generalizing x with
          | nil => rfl
          | cons b bs hind => simp [finalMask,ha b (by simp), hind (fun y hy => ha y (by simp [hy]))]
        rw [hz hall]
        exact hc
      | succ k =>
        have hboth : check as k (m &&& a.2) = true ∧ check as (k+1) m = true := by simpa only [check,Bool.and_eq_true] using hc
        apply ih (r:=k+1) (m:=m) hboth.2
        simpa [h] using hn
    | true =>
      cases r with
      | zero => simp [h] at hn
      | succ k =>
        simp only [finalMask,h,↓reduceIte]
        have hboth : check as k (m &&& a.2) = true ∧ check as (k+1) m = true := by simpa only [check,Bool.and_eq_true] using hc
        apply ih (r:=k) (m:=m &&& a.2) hboth.1
        simpa [h] using hn

private theorem final_bits (sel : Nat × Nat → Bool) (rs : List (Nat × Nat)) (m j : Nat) :
    (finalMask sel rs m).testBit j = true ↔ m.testBit j = true ∧
      ∀ z ∈ rs, sel z = true → z.2.testBit j = true := by
  induction rs generalizing m with
  | nil => simp [finalMask]
  | cons a as ih =>
    cases h : sel a <;> simp [finalMask,h,ih,Nat.testBit_and,and_assoc]

private theorem final_le (sel : Nat × Nat → Bool) (rs : List (Nat × Nat)) (m : Nat) :
    finalMask sel rs m ≤ m := by
  induction rs generalizing m with
  | nil => rfl
  | cons a as ih =>
    cases h : sel a <;> simp only [finalMask,h,Bool.false_eq_true,↓reduceIte]
    · exact ih m
    · exact (ih _).trans (Nat.and_le_left)

private def decode8 (n : Nat) : Finset (Fin 8) := univ.filter (fun i => n.testBit i.val)
private abbrev EightSet := Finset (Fin 8)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
private def validTables : Bool :=
  decide ((table.map (fun row => decode8 row.1)).Nodup) &&
  ((List.finRange 256).all fun j =>
    (full.testBit j.val == ((decode8 j.val).card == 4)) &&
    (table.all fun row => row.2.testBit j.val ==
      (full.testBit j.val && decide (¬decode8 j.val ⊆ decode8 row.1)))) &&
  decide ((table.map (fun row => decode8 row.1)).toFinset = (univ : EightSet).powersetCard 6)
private theorem valid_tables : validTables = true := by decide +kernel

private theorem decode8_inj (m n : Nat) (hm : m<256) (hn : n<256) (h : decode8 m=decode8 n) : m=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<8
  · simpa [decode8] using Finset.ext_iff.mp h (⟨i,hi⟩ : Fin 8)
  · have hp : 256 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8 ≤ i)
    rw [Nat.testBit_lt_two_pow (hm.trans_le hp),Nat.testBit_lt_two_pow (hn.trans_le hp)]

theorem bound_of_check (certificate : check table 6 full = true) (D : Finset (Finset (Fin 8))) (hb : ∀ B ∈ D, B.card = 6) (hn : D.card ≤ 6) :
    6 ≤ (((Finset.univ : EightSet).powersetCard 4).filter (fun Q => ∀ B ∈ D, ¬ Q ⊆ B)).card := by
  classical
  have h := valid_tables
  simp only [validTables,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    true_implies,beq_iff_eq] at h
  obtain ⟨⟨hnod, specs⟩, htable⟩ := h
  let block := fun z : Nat × Nat => decode8 z.1
  let sel := fun z : Nat × Nat => decide (block z ∈ D)
  have hmap : (table.filter sel).map block = (table.map block).filter (fun B => decide (B ∈ D)) := by
    simp [sel,List.filter_map,Function.comp_def]
  have hnd : ((table.filter sel).map block).Nodup := hmap ▸ hnod.filter _
  have hlen : (table.filter sel).length ≤ 6 := by
    have hsub : ((table.filter sel).map block).toFinset ⊆ D := by
      intro B hB
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
      exact of_decide_eq_true (List.mem_filter.mp ha).2
    have hh := (Finset.card_le_card hsub).trans hn
    simpa [List.toFinset_card_of_nodup hnd] using hh
  let last := finalMask sel table full
  have hlast := (final_le sel table full).trans_lt (by decide : full < 2^256)
  have hcard := enough_card last hlast (check_sound sel table 6 full certificate hlen)
  have hbound {j : Nat} (hj : j ∈ support last) : j<256 := by simpa [support] using (Finset.mem_filter.mp hj).1
  have inject : Set.InjOn decode8 (support last : Set Nat) :=
    fun m hm n hn he => decode8_inj m n (hbound hm) (hbound hn) he
  have sub : (support last).image decode8 ⊆
      (((Finset.univ : EightSet).powersetCard 4).filter (fun Q => ∀ B ∈ D, ¬ Q ⊆ B)) := by
    intro Q hQ
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hQ
    have hjb := (Finset.mem_filter.mp hj).2
    have info := (final_bits sel table full j).mp hjb
    have s := specs (⟨j,hbound hj⟩ : Fin 256)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,?_⟩
    · simpa [info.1] using s.1.symm
    · intro B hB
      have memB : B ∈ (table.map block).toFinset := by
        rw [show (table.map block).toFinset = _ from htable]
        exact mem_powersetCard.mpr ⟨subset_univ _,hb B hB⟩
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp memB)
      have selected : sel z = true := by simpa [sel] using hB
      have included := info.2 z hz selected
      have correct := s.2 z hz
      simpa [included,info.1,block] using correct.symm
  rw [← Finset.card_image_of_injOn inject] at hcard
  exact hcard.trans (Finset.card_le_card sub)

#print axioms bound_of_check
end Design13.Links
