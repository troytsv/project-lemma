module

public import FivePoint004.FiveBridge

@[expose] public section

open Finset

namespace FivePoint

private def normalized {p : ℕ} (x y z : ZMod p) : Finset (ZMod p) := {0, 1, x, y, z}

private def check (p bound : ℕ) [NeZero p] : Prop :=
  ∀ x y z : ZMod p, x.val < y.val → y.val < z.val →
    let B := normalized x y z
    B.card = 5 → Disjoint B (offdiag B) → bound ≤ (SparseSpec.reflected B).card

private instance (p bound : ℕ) [NeZero p] : Decidable (check p bound) := by
  unfold check
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check13 : check 13 17 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check17 : check 17 16 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check19 : check 19 17 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check23 : check 23 17 := by decide +kernel

private theorem check2 : check 2 17 := by decide +kernel
private theorem check3 : check 3 17 := by decide +kernel
private theorem check5 : check 5 17 := by decide +kernel
private theorem check7 : check 7 17 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check11 : check 11 17 := by decide +kernel

private theorem normalized_triple {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
    (hc : B.card = 5) (h0 : 0 ∈ B) (h1 : 1 ∈ B) :
    ∃ x y z, x.val < y.val ∧ y.val < z.val ∧ B = normalized x y z := by
  let S : Finset (ZMod p) := {0,1}
  have hS : S ⊆ B := by
    intro t ht
    simp only [S, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hSc : S.card = 2 := by simp [S]
  have hdiff : (B \ S).card = 3 := by rw [card_sdiff_of_subset hS, hc, hSc]
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hdiff
  have hbase := sdiff_union_of_subset hS
  rw [he] at hbase
  have go (x y z : ZMod p) (hxy : x.val < y.val) (hyz : y.val < z.val)
      (hs : ({a,b,c} : Finset (ZMod p)) = {x,y,z}) :
      ∃ x y z, x.val < y.val ∧ y.val < z.val ∧ B = normalized x y z := by
    refine ⟨x,y,z,hxy,hyz,?_⟩
    rw [hs] at hbase
    rw [← hbase]
    ext t
    simp only [normalized, S, mem_union, mem_insert, mem_singleton]
    tauto
  have va : a.val ≠ b.val := fun h => hab (ZMod.val_injective p h)
  have vb : a.val ≠ c.val := fun h => hac (ZMod.val_injective p h)
  have vc : b.val ≠ c.val := fun h => hbc (ZMod.val_injective p h)
  by_cases h₁ : a.val < b.val
  · by_cases h₂ : b.val < c.val
    · exact go a b c h₁ h₂ rfl
    · by_cases h₃ : a.val < c.val
      · exact go a c b h₃ (by omega) (by ext; simp; tauto)
      · exact go c a b (by omega) h₁ (by ext; simp; tauto)
  · by_cases h₂ : a.val < c.val
    · exact go b a c (by omega) h₂ (by ext; simp; tauto)
    · by_cases h₃ : b.val < c.val
      · exact go b c a h₃ (by omega) (by ext; simp; tauto)
      · exact go c b a (by omega) (by omega) (by ext; simp; tauto)

private theorem apply_check {p bound : ℕ} [Fact p.Prime] (h : check p bound)
    (B : Finset (ZMod p)) (hc : B.card = 5) (hf : SparseSpec.progressionFree B) :
    bound ≤ (SparseSpec.reflected B).card := by
  obtain ⟨C,hC,h0,h1,fC,rC⟩ := normalize_pair B hc hf
  obtain ⟨x,y,z,hxy,hyz,he⟩ := normalized_triple hC h0 h1
  have hd := disjoint_offdiag C fC
  rw [← rC, he]
  rw [he] at hC hd
  exact h x y z hxy hyz hC hd

private theorem smallPrimes {p : ℕ} (hp : p.Prime) (h : p < 29) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
  have hl := hp.two_le
  interval_cases p <;> norm_num at hp
  all_goals norm_num

theorem no_five_at_small_prime {p : ℕ} [Fact p.Prime] (hp : p ≤ 13)
    (B : Finset (ZMod p)) (hc : B.card = 5) (hf : SparseSpec.progressionFree B) : False := by
  have h := smallPrimes (Fact.out : p.Prime) (by omega)
  have hn : 17 ≤ (SparseSpec.reflected B).card := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact apply_check check2 B hc hf
    · exact apply_check check3 B hc hf
    · exact apply_check check5 B hc hf
    · exact apply_check check7 B hc hf
    · exact apply_check check11 B hc hf
    · exact apply_check check13 B hc hf
    all_goals omega
  have hu := card_le_univ (SparseSpec.reflected B)
  rw [ZMod.card] at hu
  omega

theorem reflection_ge_on_small_prime {p : ℕ} [Fact p.Prime] (hp : p < 29)
    (B : Finset (ZMod p)) (hc : B.card = 5) (hf : SparseSpec.progressionFree B) :
    (if p = 17 then 16 else 17) ≤ (SparseSpec.reflected B).card := by
  by_cases h : p ≤ 13
  · exact False.elim (no_five_at_small_prime h B hc hf)
  have he := smallPrimes (Fact.out : p.Prime) hp
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  any_goals omega
  · simpa using apply_check check17 B hc hf
  · simpa using apply_check check19 B hc hf
  · simpa using apply_check check23 B hc hf

private def witness17 : Finset (ZMod 17) := {0,1,3,7,8}
private def witness19 : Finset (ZMod 19) := {0,1,3,4,9}

private instance {p : ℕ} [NeZero p] (B : Finset (ZMod p)) :
    Decidable (SparseSpec.progressionFree B) := by
  unfold SparseSpec.progressionFree
  infer_instance

theorem sharp_at_seventeen :
    ∃ B : Finset (ZMod 17), B.card = 5 ∧ SparseSpec.progressionFree B ∧
      (SparseSpec.reflected B).card = 16 :=
  ⟨witness17, by decide +kernel⟩

theorem sharp_at_nineteen :
    ∃ B : Finset (ZMod 19), B.card = 5 ∧ SparseSpec.progressionFree B ∧
      (SparseSpec.reflected B).card = 17 :=
  ⟨witness19, by decide +kernel⟩

private def witness23 : Finset (ZMod 23) := {0,1,3,4,11}

theorem sharp_at_twenty_three :
    ∃ B : Finset (ZMod 23), B.card = 5 ∧ SparseSpec.progressionFree B ∧
      (SparseSpec.reflected B).card = 17 :=
  ⟨witness23, by decide +kernel⟩

end FivePoint
