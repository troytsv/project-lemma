import Mathlib.Tactic

/-! Ordered coincidence pressure for a ternary word family with a fixed symbol. -/

namespace CoverForty.PencilCenter

open Finset

def sameSymbol {P : Type*} (s : Finset P) (f : P → Fin 3) (x : P) : ℤ :=
  ((s.filter fun y => f y = f x).card : ℤ) - 1

private theorem count_bound (n : ℤ) : 4 * n - 6 ≤ n * (n - 1) := by
  by_cases h : n ≤ 2
  · nlinarith [mul_nonneg (show 0 ≤ 2 - n by omega) (show 0 ≤ 3 - n by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ n - 2 by omega) (show 0 ≤ n - 3 by omega)]

/-- Eight points in one ternary column give at least fourteen ordered coincidences. -/
theorem column_coincidences {P : Type*} (s : Finset P) (eight : 8 ≤ s.card)
    (f : P → Fin 3) : 14 ≤ ∑ x ∈ s, sameSymbol s f x := by
  let count (i : Fin 3) : ℤ := ((s.filter fun x => f x = i).card : ℤ)
  have fiber := sum_fiberwise_of_maps_to' (s := s) (t := (univ : Finset (Fin 3))) (g := f)
    (fun x _ => mem_univ (f x)) (fun i => count i - 1)
  have split : ∑ i : Fin 3, count i * (count i - 1) = ∑ x ∈ s, sameSymbol s f x := by
    simpa only [sum_const,nsmul_eq_mul,count,sameSymbol] using fiber
  have fiberMass := sum_fiberwise_of_maps_to' (s := s) (t := (univ : Finset (Fin 3))) (g := f)
    (fun x _ => mem_univ (f x)) (fun _ => (1 : ℤ))
  have mass : ∑ i : Fin 3, count i = (s.card : ℤ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one,count] using fiberMass
  have bound := Finset.sum_le_sum (s := (univ : Finset (Fin 3)))
    (fun i _ => count_bound (count i))
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mass,split] at bound
  omega

/-- Three ternary columns give at least forty-two ordered coincidences. -/
theorem three_column_coincidences {P : Type*} (s : Finset P) (eight : 8 ≤ s.card)
    (word : P → Fin 3 → Fin 3) : 42 ≤ ∑ x ∈ s, ∑ i : Fin 3, sameSymbol s (fun y => word y i) x := by
  rw [sum_comm]
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin 3)))
    (fun i _ => column_coincidences s eight (fun y => word y i))
  simpa using h

/-- The three remaining ternary columns cannot each point charge at most five total repeats. -/
theorem no_eight_with_five_repeats {P : Type*} (s : Finset P) (eight : 8 ≤ s.card)
    (word : P → Fin 3 → Fin 3)
    (budget : ∀ x ∈ s, ∑ i : Fin 3, sameSymbol s (fun y => word y i) x ≤ 5) : False := by
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq eight
  have sub (i : Fin 3) (x : P) : sameSymbol t (fun y => word y i) x ≤ sameSymbol s (fun y => word y i) x := by
    have h := card_le_card (filter_subset_filter (fun y => word y i = word x i) hts)
    dsimp [sameSymbol]
    omega
  have upper : ∑ x ∈ t, ∑ i : Fin 3, sameSymbol t (fun y => word y i) x ≤ 40 := by
    have h := Finset.sum_le_sum (s := t) (fun x hx =>
      (Finset.sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ => sub i x)).trans (budget x (hts hx)))
    simpa [ht] using h
  have lower := three_column_coincidences t (by omega) word
  omega

/-- Matching ternary symbols produce distinct overlaps beyond the shared block. -/
theorem no_shared_block_family {P B : Type*} [DecidableEq P] [DecidableEq B]
    (s : Finset P) (eight : 8 ≤ s.card) (row : P → Finset B) (shared : B)
    (label : Fin 3 × Fin 3 ↪ B) (word : P → Fin 3 → Fin 3)
    (outside : ∀ p, label p ≠ shared)
    (fixed : ∀ x ∈ s, shared ∈ row x)
    (spokes : ∀ x ∈ s, ∀ i, label (i, word x i) ∈ row x)
    (budget : ∀ x ∈ s, ∑ y ∈ s.erase x, (((row x ∩ row y).card : ℤ) - 1) ≤ 5) : False := by
  apply no_eight_with_five_repeats s eight word
  intro x hx
  have score (i : Fin 3) : sameSymbol s (fun y => word y i) x =
      ∑ y ∈ s.erase x, (if word y i = word x i then 1 else 0 : ℤ) := by
    rw [sameSymbol, sum_boole, filter_erase]
    have h := card_erase_add_one (show x ∈ s.filter (fun y => word y i = word x i) by simp [hx])
    omega
  have pair (y : P) (hy : y ∈ s.erase x) :
      ∑ i : Fin 3, (if word y i = word x i then 1 else 0 : ℤ) ≤
      ((row x ∩ row y).card : ℤ) - 1 := by
    let matchCols := univ.filter (fun i : Fin 3 => word y i = word x i)
    let tagged (i : Fin 3) := label (i, word x i)
    have inj : Function.Injective tagged := fun a b h => congrArg Prod.fst (label.injective h)
    have noShare : shared ∉ matchCols.image tagged := by
      intro h
      obtain ⟨i, _, hi⟩ := mem_image.mp h
      exact outside (i, word x i) hi
    have sub : insert shared (matchCols.image tagged) ⊆ row x ∩ row y := by
      intro b hb
      obtain rfl | hb := mem_insert.mp hb
      · exact mem_inter.mpr ⟨fixed x hx, fixed y (mem_of_mem_erase hy)⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
        have eq := (mem_filter.mp hi).2
        exact mem_inter.mpr ⟨spokes x hx i, by simpa only [tagged, eq] using spokes y (mem_of_mem_erase hy) i⟩
    have h := card_le_card sub
    rw [card_insert_of_notMem noShare,card_image_of_injective _ inj] at h
    rw [sum_boole]
    change (matchCols.card : ℤ) ≤ _
    omega
  simp_rw [score]
  rw [sum_comm]
  exact (sum_le_sum pair).trans (budget x hx)

#print axioms no_eight_with_five_repeats
#print axioms no_shared_block_family

end CoverForty.PencilCenter
