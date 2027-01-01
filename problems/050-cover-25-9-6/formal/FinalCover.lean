import FaceKernels

/- Weighted deletion on concrete five- and six-levels. The anchor U can
   be any finite set. Signed integral coefficients allow clearing all
   denominators, and the block ID map need not be injective. -/
set_option autoImplicit false

namespace MixedDeletion
open Finset CoverFaces

variable {α ι : Type*} [DecidableEq α] {S T V : Finset α}

def dropCost (M : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((6 - i : ℕ) : ℤ) * M i + (i : ℤ) * M (i - 1)

/-- Each label of T is removed once; the cardinalities split at U ∩ T. -/
theorem eraseCost (M : ℕ → ℤ) (U : Finset α) (cT : T.card = 6) :
    (∑ x ∈ T, M (U ∩ T.erase x).card) = dropCost M (U ∩ T).card := by
  have yes : (∑ x ∈ T ∩ U, M (U ∩ T.erase x).card) =
      ∑ _x ∈ T ∩ U, M ((U ∩ T).card - 1) := by
    refine sum_congr rfl ?_
    intro x hx
    have h : x ∈ U ∩ T := mem_inter.mpr (mem_inter.mp hx).symm
    rw [inter_erase, card_erase_of_mem h]
  have no : (∑ x ∈ T \ U, M (U ∩ T.erase x).card) =
      ∑ _x ∈ T \ U, M (U ∩ T).card := by
    refine sum_congr rfl ?_
    intro x hx
    have h : x ∉ U ∩ T := fun h' => (mem_sdiff.mp hx).2 (mem_inter.mp h').1
    rw [inter_erase, erase_eq_of_notMem h]
  rw [← sum_inter_add_sum_sdiff T U (fun x => M (U ∩ T.erase x).card),
      yes, no, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      inter_comm T U, card_sdiff, cT, add_comm]
  rfl

/-- The actual five-faces of T are precisely those deletions, without repeats. -/
theorem faces (M : ℕ → ℤ) (U : Finset α) (cT : T.card = 6) :
    (∑ V ∈ T.powersetCard 5, M (U ∩ V).card) = dropCost M (U ∩ T).card := by
  rw [← eraseCost M U cT]
  symm
  refine sum_bij (fun x _ => T.erase x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    exact mem_powersetCard.mpr ⟨erase_subset x T, by rw [card_erase_of_mem hx, cT]⟩
  · intro x hx y _ h
    exact (erase_inj T hx).mp h
  · intro V hV
    obtain ⟨sub, cv⟩ := mem_powersetCard.mp hV
    have one : (T \ V).card = 1 := by rw [card_sdiff_of_subset sub, cT, cv]
    obtain ⟨x, eq⟩ := card_eq_one.mp one
    have hx : x ∈ T \ V := by rw [eq]; exact mem_singleton_self x
    obtain ⟨xt, xv⟩ := mem_sdiff.mp hx
    refine ⟨x, xt, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro y hy
      exact mem_erase.mpr ⟨fun h => xv (h ▸ hy), sub hy⟩
    · rw [card_erase_of_mem xt, cT, cv]

/-- Swap containment flags for arbitrary signed weights. The five-face V = U,
    when available, remains in the sum. -/
theorem weighted (S U : Finset α) (M : ℕ → ℤ) (w : Finset α → ℤ) :
    (∑ V ∈ S.powersetCard 5, M (U ∩ V).card *
      (∑ T ∈ (S.powersetCard 6).filter (V ⊆ ·), w T)) =
    ∑ T ∈ S.powersetCard 6, dropCost M (U ∩ T).card * w T := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro T hT
  obtain ⟨sub, ct⟩ := mem_powersetCard.mp hT
  have cut : (S.powersetCard 5).filter (· ⊆ T) = T.powersetCard 5 := by
    ext V
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Finset.Subset.trans h.1 sub, h.2⟩, h.1⟩⟩
  rw [← sum_filter, cut, ← sum_mul, faces M U ct]

variable (I : Finset ι) (A : ι → Finset α) (b : ι → ℤ)

/-- A nine-block containing a five-face contributes four extensions; there
    are twenty ambient extensions. No cover assumption is needed for equality. -/
theorem link (ground : S.card = 25) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, (A i).card = 9) (hV : V ∈ S.powersetCard 5) :
    (∑ T ∈ (S.powersetCard 6).filter (V ⊆ ·), (mass I A b T - 1)) =
    4 * (mass I A b V - 5) := by
  obtain ⟨sub, cv⟩ := mem_powersetCard.mp hV
  have le6 : V.card ≤ 6 := by omega
  have count : ((S.powersetCard 6).filter (V ⊆ ·)).card = 20 := by
    rw [card_filter_powersetCard_subset V S 6 sub le6, ground, cv]
    decide
  rw [sum_sub_distrib, through I A b fit le6, sum_const, count, nsmul_eq_mul, mul_sub]
  refine congrArg₂ (· - ·) ?_ (by decide)
  unfold mass
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have four : (((A i).card - V.card).choose (6 - V.card) : ℤ) = 4 := by
    rw [size i hi, cv]
    decide
  rw [four, mul_ite, mul_zero]

/-- For ordinary blocks set b = 1. The displayed weights are then 4g and w. -/
theorem mixed (ground : S.card = 25) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, (A i).card = 9) (U : Finset α) (M : ℕ → ℤ) :
    (∑ V ∈ S.powersetCard 5, M (U ∩ V).card * (4 * (mass I A b V - 5))) =
    ∑ T ∈ S.powersetCard 6, dropCost M (U ∩ T).card * (mass I A b T - 1) := by
  rw [← weighted S U M (fun T => mass I A b T - 1)]
  exact sum_congr rfl fun _ hV => congrArg (_ * ·) (link I A b ground fit size hV).symm

/-- Controls: when U is a five-face, its own contribution is one, not five
    (swapped multiplicities), and not zero (omitted diagonal). -/
def spike (j : ℕ) : ℤ := if j = 5 then 1 else 0

theorem selfControl {U : Finset α} (cT : T.card = 6) (cU : U.card = 5) (sub : U ⊆ T) :
    let z := ∑ V ∈ T.powersetCard 5, spike (U ∩ V).card
    z = 1 ∧ z ≠ 5 ∧ z ≠ 0 := by
  dsimp only
  rw [faces spike U cT, inter_eq_left.mpr sub, cU]
  decide

end MixedDeletion



set_option autoImplicit false

namespace GlobalCounting
open Finset CoverFaces

variable {α ι : Type*} [DecidableEq α]

/-- Deduplicate then pad with unused nine-sets. No coverage is lost. -/
theorem normalize (S : Finset α) (I : Finset ι) (A : ι → Finset α)
    (ground : S.card = 25) (small : I.card ≤ 2212)
    (fit : ∀ i ∈ I, A i ∈ S.powersetCard 9)
    (cover : ∀ T ∈ S.powersetCard 6, ∃ i ∈ I, T ⊆ A i) :
    ∃ B : Finset (Finset α), B ⊆ S.powersetCard 9 ∧ B.card = 2212 ∧
      ∀ T ∈ S.powersetCard 6, ∃ C ∈ B, T ⊆ C := by
  classical
  have imagefit : I.image A ⊆ S.powersetCard 9 := by
    intro C hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    exact fit i hi
  have ample : 2212 ≤ (S.powersetCard 9).card := by
    rw [card_powersetCard, ground]
    decide
  obtain ⟨B, h1, h2, h3⟩ := exists_subsuperset_card_eq imagefit (card_image_le.trans small) ample
  refine ⟨B, h2, h3, ?_⟩
  intro T ht
  obtain ⟨i, hi, h⟩ := cover T ht
  exact ⟨A i, h1 (mem_image_of_mem A hi), h⟩

/-- Each member of B is a physical, distinct nine-set. -/
def degree (B : Finset (Finset α)) (V : Finset α) : ℤ :=
  mass B id (fun _ => 1) V

def w (B : Finset (Finset α)) (T : Finset α) : ℤ := degree B T - 1
def g (B : Finset (Finset α)) (U : Finset α) : ℤ := degree B U - 5

theorem degree_card (B : Finset (Finset α)) (V : Finset α) :
    degree B V = ((B.filter (V ⊆ ·)).card : ℤ) := by
  unfold degree mass
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

theorem degree_sum (S : Finset α) (B : Finset (Finset α)) (j : ℕ)
    (fit : B ⊆ S.powersetCard 9) :
    (∑ U ∈ S.powersetCard j, degree B U) = ((B.card : ℤ) * (Nat.choose 9 j : ℤ)) := by
  have fit' : ∀ C ∈ B, id C ⊆ S := fun C hC => (mem_powersetCard.mp (fit hC)).1
  have h0 : (∅ : Finset α).card ≤ j := by simp
  have h := through B id (fun _ => (1 : ℤ)) fit' h0
  unfold degree
  simp only [empty_subset, filter_true, id_eq, card_empty, Nat.sub_zero, ite_true, mul_one] at h
  rw [h]
  have he : (∑ C ∈ B, (C.card.choose j : ℤ)) = ∑ _C ∈ B, (Nat.choose 9 j : ℤ) := by
    exact sum_congr rfl fun C hC => by rw [(mem_powersetCard.mp (fit hC)).2]
  rw [he, sum_const, nsmul_eq_mul]

theorem excess_total (S : Finset α) (B : Finset (Finset α))
    (ground : S.card = 25) (fit : B ⊆ S.powersetCard 9) (size : B.card = 2212) :
    (∑ U ∈ S.powersetCard 5, g B U) = 13062 ∧
    (∑ T ∈ S.powersetCard 6, w B T) = 8708 := by
  constructor
  · simp only [g, sum_sub_distrib, degree_sum S B 5 fit, size, sum_const, card_powersetCard,
      ground, nsmul_eq_mul]
    decide
  · simp only [w, sum_sub_distrib, degree_sum S B 6 fit, size, sum_const, card_powersetCard,
      ground, nsmul_eq_mul]
    decide

def pairSum (B : Finset (Finset α)) (f : ℕ → ℤ) : ℤ :=
  ∑ X ∈ B, ∑ Y ∈ B, f (X ∩ Y).card

theorem squared_moment (S : Finset α) (B : Finset (Finset α)) (j : ℕ)
    (fit : B ⊆ S.powersetCard 9) :
    (∑ U ∈ S.powersetCard j, degree B U * degree B U) =
      pairSum B (fun i => (i.choose j : ℤ)) := by
  unfold degree pairSum
  have fit' : ∀ C ∈ B, id C ⊆ S := fun C hC => (mem_powersetCard.mp (fit hC)).1
  simpa using square B id (fun _ => (1 : ℤ)) fit' j

/-- Number of six-extensions contributing to the square defect of U. -/
def localSquare (S : Finset α) (B : Finset (Finset α)) (U : Finset α) : ℤ :=
  ∑ T ∈ (S.powersetCard 6).filter (U ⊆ ·), w B T * w B T

theorem square_aggregate (S : Finset α) (B : Finset (Finset α)) :
    (∑ U ∈ S.powersetCard 5, localSquare S B U) =
      6 * (∑ T ∈ S.powersetCard 6, w B T * w B T) := by
  unfold localSquare
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro T hT
  obtain ⟨ht, ct⟩ := mem_powersetCard.mp hT
  rw [← sum_filter]
  have cut : (S.powersetCard 5).filter (· ⊆ T) = T.powersetCard 5 := by
    ext U
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Finset.Subset.trans h.1 ht, h.2⟩, h.1⟩⟩
  rw [cut, sum_const, nsmul_eq_mul, card_powersetCard, ct]
  rfl

/-- Ordered distinct local member pairs with global intersection k (k=7,8). -/
def localPairs (B : Finset (Finset α)) (U : Finset α) (k : ℕ) : ℤ :=
  ∑ X ∈ B, ∑ Y ∈ B, if U ⊆ X ∩ Y ∧ (X ∩ Y).card = k then 1 else 0

theorem pairs_aggregate (S : Finset α) (B : Finset (Finset α)) (k : ℕ)
    (fit : B ⊆ S.powersetCard 9) :
    (∑ U ∈ S.powersetCard 5, localPairs B U k) =
      pairSum B (fun i => if i = k then (i.choose 5 : ℤ) else 0) := by
  unfold localPairs pairSum
  rw [sum_comm]
  apply sum_congr rfl
  intro X hX
  rw [sum_comm]
  apply sum_congr rfl
  intro Y _
  by_cases h : (X ∩ Y).card = k
  · simp only [h, eq_self, and_true, ite_true]
    rw [← sum_filter]
    have sub : X ∩ Y ⊆ S := Finset.Subset.trans inter_subset_left (mem_powersetCard.mp (fit hX)).1
    have cut : (S.powersetCard 5).filter (· ⊆ X ∩ Y) = (X ∩ Y).powersetCard 5 := by
      ext U
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h' => ⟨h'.2, h'.1.2⟩, fun h' => ⟨⟨Finset.Subset.trans h'.1 sub, h'.2⟩, h'.1⟩⟩
    rw [cut, sum_const, nsmul_eq_mul, card_powersetCard, h, mul_one]
  · simp [h]


/-- Squared degree shifted by a constant, before specializing the level. -/
theorem shifted_square {β : Type*} (F : Finset β) (d : β → ℤ) (c : ℤ) :
    (∑ X ∈ F, (d X - c) * (d X - c)) =
      (∑ X ∈ F, d X * d X) - 2 * c * (∑ X ∈ F, d X) + (F.card : ℤ) * (c * c) := by
  calc
    _ = ∑ X ∈ F, (d X * d X - (2 * c) * d X + c * c) := by
      apply sum_congr rfl
      intro X _
      rw [sub_mul, mul_sub, mul_sub, mul_comm (d X) c]
      rw [show (2 : ℤ) * c = c + c by omega, add_mul]
      omega
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_assoc]

/-- Intersection rule, including diagonal. Denominator 136000 clears the
    costs in the final (2213) comparison. -/
def scaledF (i : ℕ) : ℤ :=
  1071426 * (i.choose 6 : ℤ) - 217056 * (i.choose 5 : ℤ) -
    2856000 * (if i = 7 then 1 else 0) - 14994000 * (if i = 8 then 1 else 0)

def scaledCost (S : Finset α) (B : Finset (Finset α)) (U : Finset α) : ℤ :=
  217056 * (g B U * g B U) + 2456432 * g B U - 178571 * localSquare S B U +
    136000 * localPairs B U 7 + 267750 * localPairs B U 8

private theorem pairSumF (B : Finset (Finset α)) :
    pairSum B scaledF =
      1071426 * pairSum B (fun i => (i.choose 6 : ℤ)) -
      217056 * pairSum B (fun i => (i.choose 5 : ℤ)) -
      136000 * pairSum B (fun i => if i = 7 then (i.choose 5 : ℤ) else 0) -
      267750 * pairSum B (fun i => if i = 8 then (i.choose 5 : ℤ) else 0) := by
  unfold pairSum
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro X _
  apply sum_congr rfl
  intro Y _
  unfold scaledF
  by_cases h : (X ∩ Y).card = 7
  · simp [h]; decide
  · by_cases h' : (X ∩ Y).card = 8
    · simp [h']; decide
    · simp [h, h']

theorem sumCostIdentity (S : Finset α) (B : Finset (Finset α))
    (ground : S.card = 25) (fit : B ⊆ S.powersetCard 9) (size : B.card = 2212) :
    (∑ U ∈ S.powersetCard 5, scaledCost S B U) + pairSum B scaledF = -76161072120 := by
  have E := excess_total S B ground fit size
  have H5 : (∑ U ∈ S.powersetCard 5, g B U * g B U) =
      pairSum B (fun i => (i.choose 5 : ℤ)) - (1260 * 2212 - 1328250) := by
    unfold g
    rw [shifted_square, squared_moment S B 5 fit, degree_sum S B 5 fit,
      card_powersetCard, ground, size]
    rw [show Nat.choose 9 5 = 126 by decide, show Nat.choose 25 5 = 53130 by decide]
    omega
  have H6 : (∑ T ∈ S.powersetCard 6, w B T * w B T) =
      pairSum B (fun i => (i.choose 6 : ℤ)) - (177100 + 2 * 8708) := by
    unfold w
    rw [shifted_square, squared_moment S B 6 fit, degree_sum S B 6 fit,
      card_powersetCard, ground, size]
    rw [show Nat.choose 9 6 = 84 by decide, show Nat.choose 25 6 = 177100 by decide]
    omega
  unfold scaledCost
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_add_distrib]
  simp only [← mul_sum]
  rw [H5, E.1, square_aggregate, H6, pairs_aggregate S B 7 fit, pairs_aggregate S B 8 fit, pairSumF]
  omega


/-- Signed degree weights, independently indexed on both sides. -/
def weightedPair (B : Finset (Finset α)) (m : Finset α → ℤ) (f : ℕ → ℤ) : ℤ :=
  ∑ X ∈ B, ∑ Y ∈ B, f (X ∩ Y).card * (m X * m Y)

/-- The binomial moments of six-sets, weighted by their actual block degrees. -/
theorem lifted_moment (S : Finset α) (B : Finset (Finset α)) (j : ℕ) (hj : j ≤ 6)
    (fit : B ⊆ S.powersetCard 9) :
    weightedPair (S.powersetCard 6) (degree B) (fun i => (i.choose j : ℤ)) =
      ((Nat.choose (9-j) (6-j) : ℤ) * (Nat.choose (9-j) (6-j) : ℤ)) *
        pairSum B (fun i => (i.choose j : ℤ)) := by
  have f6 : ∀ T ∈ S.powersetCard 6, id T ⊆ S := fun T ht => (mem_powersetCard.mp ht).1
  have f9 : ∀ C ∈ B, id C ⊆ S := fun C hc => (mem_powersetCard.mp (fit hc)).1
  have through6 (V : Finset α) (hV : V ∈ S.powersetCard j) :
      mass (S.powersetCard 6) id (degree B) V =
        (Nat.choose (9-j) (6-j) : ℤ) * degree B V := by
    have cv := (mem_powersetCard.mp hV).2
    change (∑ T ∈ S.powersetCard 6, if V ⊆ T then degree B T else 0) = _
    rw [← sum_filter]
    unfold degree
    rw [through B id (fun _ => (1 : ℤ)) f9 (j := 6) (by rw [cv]; exact hj)]
    unfold mass
    rw [mul_sum]
    apply sum_congr rfl
    intro C hc
    have cc := (mem_powersetCard.mp (fit hc)).2
    simp only [id_eq, cc, cv, mul_one, mul_ite, mul_zero]
  have h := square (S.powersetCard 6) id (degree B) f6 j
  simp only [id_eq] at h
  unfold weightedPair
  rw [← h, ← squared_moment S B j fit, mul_sum]
  apply sum_congr rfl
  intro V hV
  rw [through6 V hV]
  -- (ab)(ab)=(aa)(bb)
  ac_rfl

def W (i : ℕ) : ℤ :=
  135507 * (i.choose 0 : ℤ) + 20625 * (i.choose 1 : ℤ) -
  98175 * (i.choose 2 : ℤ) + 589050 * (i.choose 3 : ℤ) -
  4908750 * (i.choose 4 : ℤ) + 34773585 * (i.choose 5 : ℤ) +
  1066065 * (i.choose 6 : ℤ)

/-- Multiply the six-set intersection weights by 340340000 to clear denominators. -/
def Wtab : ℕ → ℤ
  | 0 => 135507
  | 1 => 156132
  | 2 => 78582
  | 3 => 491907
  | 4 => -2923593
  | 5 => 15377217
  | 6 => 146643957
  | _ => 0

theorem W_exact (i : ℕ) (hi : i ≤ 6) : W i = Wtab i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def Wlift (i : ℕ) : ℤ :=
  956137392 * (i.choose 0 : ℤ) + 64680000 * (i.choose 1 : ℤ) -
  120264375 * (i.choose 2 : ℤ) + 235620000 * (i.choose 3 : ℤ) -
  490875000 * (i.choose 4 : ℤ) + 556377360 * (i.choose 5 : ℤ) +
  1066065 * (i.choose 6 : ℤ)

/- Exact lift from all ordered block pairs to ordered six-set pairs.
   The coefficients are the binomial basis of W times choose(9-j,6-j)^2. -/
theorem W_lift (S : Finset α) (B : Finset (Finset α)) (fit : B ⊆ S.powersetCard 9) :
    weightedPair (S.powersetCard 6) (degree B) W = pairSum B Wlift := by
  have lin (F : Finset (Finset α)) (m : Finset α → ℤ) :
      weightedPair F m W =
      135507 * weightedPair F m (fun i => (i.choose 0 : ℤ)) +
      20625 * weightedPair F m (fun i => (i.choose 1 : ℤ)) -
      98175 * weightedPair F m (fun i => (i.choose 2 : ℤ)) +
      589050 * weightedPair F m (fun i => (i.choose 3 : ℤ)) -
      4908750 * weightedPair F m (fun i => (i.choose 4 : ℤ)) +
      34773585 * weightedPair F m (fun i => (i.choose 5 : ℤ)) +
      1066065 * weightedPair F m (fun i => (i.choose 6 : ℤ)) := by
    unfold weightedPair W
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, add_mul, sub_mul, mul_assoc]
  rw [lin]
  rw [lifted_moment S B 0 (by decide) fit, lifted_moment S B 1 (by decide) fit,
      lifted_moment S B 2 (by decide) fit, lifted_moment S B 3 (by decide) fit,
      lifted_moment S B 4 (by decide) fit, lifted_moment S B 5 (by decide) fit,
      lifted_moment S B 6 (by decide) fit]
  unfold pairSum Wlift
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro X _
  apply sum_congr rfl
  intro Y _
  simp only [← mul_assoc]
  -- Constants are checked by reduction; terms may have variable intersection sizes.
  rw [show (Nat.choose (9-0) (6-0) : ℤ) = 84 by decide,
      show (Nat.choose (9-1) (6-1) : ℤ) = 56 by decide,
      show (Nat.choose (9-2) (6-2) : ℤ) = 35 by decide,
      show (Nat.choose (9-3) (6-3) : ℤ) = 20 by decide,
      show (Nat.choose (9-4) (6-4) : ℤ) = 10 by decide,
      show (Nat.choose (9-5) (6-5) : ℤ) = 4 by decide,
      show (Nat.choose (9-6) (6-6) : ℤ) = 1 by decide]
  omega


/-- Row sum of a binomial intersection kernel over the six-level. -/
theorem row_moment (S T : Finset α) (j : ℕ) (hj : j ≤ 6)
    (ground : S.card = 25) (hT : T ∈ S.powersetCard 6) :
    (∑ R ∈ S.powersetCard 6, ((T ∩ R).card.choose j : ℤ)) =
      (Nat.choose 6 j : ℤ) * (Nat.choose (25-j) (6-j) : ℤ) := by
  obtain ⟨tS, cT⟩ := mem_powersetCard.mp hT
  have col (R : Finset α) :
      ((T ∩ R).card.choose j : ℤ) =
        ∑ U ∈ T.powersetCard j, if U ⊆ R then (1 : ℤ) else 0 := by
    rw [← sum_filter]
    have cut : (T.powersetCard j).filter (· ⊆ R) = (T ∩ R).powersetCard j := by
      ext U
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨fun x hx => mem_inter.mpr ⟨h.1.1 hx, h.2 hx⟩, h.1.2⟩,
        fun h => ⟨⟨Finset.Subset.trans h.1 inter_subset_left, h.2⟩,
          Finset.Subset.trans h.1 inter_subset_right⟩⟩
    rw [cut, sum_const, nsmul_eq_mul, card_powersetCard, mul_one]
  simp only [col]
  rw [sum_comm]
  have term (U : Finset α) (hU : U ∈ T.powersetCard j) :
      (∑ R ∈ S.powersetCard 6, if U ⊆ R then (1 : ℤ) else 0) =
        (Nat.choose (25-j) (6-j) : ℤ) := by
    obtain ⟨ut, cu⟩ := mem_powersetCard.mp hU
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      card_filter_powersetCard_subset U S 6 (Finset.Subset.trans ut tS) (by rw [cu]; exact hj),
      ground, cu]
  rw [sum_congr rfl term, sum_const, nsmul_eq_mul, card_powersetCard, cT]

theorem W_row (S T : Finset α) (ground : S.card = 25) (hT : T ∈ S.powersetCard 6) :
    (∑ R ∈ S.powersetCard 6, W (T ∩ R).card) = 23072139090 := by
  unfold W
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [row_moment S T 0 (by decide) ground hT, row_moment S T 1 (by decide) ground hT,
      row_moment S T 2 (by decide) ground hT, row_moment S T 3 (by decide) ground hT,
      row_moment S T 4 (by decide) ground hT, row_moment S T 5 (by decide) ground hT,
      row_moment S T 6 (by decide) ground hT]
  decide

/-- Expand degree = 1 + w, keeping the two cross orders and every diagonal. -/
theorem W_expand (S : Finset α) (B : Finset (Finset α)) (ground : S.card = 25)
    (fit : B ⊆ S.powersetCard 9) (size : B.card = 2212) :
    weightedPair (S.powersetCard 6) (degree B) W =
      23072139090 * (177100 + 2 * 8708) + weightedPair (S.powersetCard 6) (w B) W := by
  let F := S.powersetCard 6
  have H : (∑ T ∈ F, w B T) = 8708 := (excess_total S B ground fit size).2
  have L : F.card = 177100 := by
    dsimp [F]
    rw [card_powersetCard, ground]
    decide
  have one : (∑ T ∈ F, ∑ R ∈ F, W (T ∩ R).card) = 23072139090 * 177100 := by
    rw [sum_congr rfl (fun T hT => W_row S T ground hT), sum_const, nsmul_eq_mul, L, mul_comm]
    decide
  have left : (∑ T ∈ F, ∑ R ∈ F, W (T ∩ R).card * w B T) = 23072139090 * 8708 := by
    simp only [← sum_mul]
    rw [sum_congr rfl (fun T hT => congrArg (· * w B T) (W_row S T ground hT)), ← mul_sum, H]
  have right : (∑ T ∈ F, ∑ R ∈ F, W (T ∩ R).card * w B R) = 23072139090 * 8708 := by
    rw [sum_comm]
    simpa only [inter_comm] using left
  have split : ∀ T R : Finset α, W (T ∩ R).card * (degree B T * degree B R) =
      W (T ∩ R).card + W (T ∩ R).card * w B T + W (T ∩ R).card * w B R +
        W (T ∩ R).card * (w B T * w B R) := by
    intro T R
    have EqD (X : Finset α) : degree B X = 1 + w B X := by unfold w; omega
    rw [EqD T, EqD R]
    simp only [add_mul, mul_add, one_mul, mul_one]
    omega
  unfold weightedPair
  change (∑ T ∈ F, ∑ R ∈ F, _) = _ + ∑ T ∈ F, ∑ R ∈ F, _
  simp only [split, sum_add_distrib]
  rw [one, left, right]
  omega


/-- Cleared-denominator kernel rows used in the final global identity.
   These are separately linked to the constructive positive forms by row equality. -/
def k4row : ℕ → ℤ
  | 0 => 1800
  | 1 => -2600
  | 2 => 4088
  | 3 => -5856
  | 4 => -1632
  | 5 => 106080
  | 6 => 465120
  | _ => 0

def k5row : ℕ → ℤ
  | 0 => -6480
  | 1 => 12420
  | 2 => -29160
  | 3 => 84240
  | 4 => -293760
  | 5 => 991440
  | 6 => 12558240
  | _ => 0

def k8row : ℕ → ℤ
  | 0 => 2268
  | 1 => -1764
  | 2 => 1701
  | 3 => -2025
  | 4 => 2970
  | 5 => -5346
  | 6 => 11583
  | 7 => -27027
  | 8 => 0
  | 9 => 3243240
  | _ => 0

def rrow : ℕ → ℤ
  | 0 => 6753
  | 1 => 12143
  | 2 => 9235
  | _ => 0

theorem decomposeW (i : ℕ) (hi : i ≤ 6) :
    416160 * W i = 22800375 * k4row i + 4015088 * k5row i + 6126120 * rrow i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem decomposeF (i : ℕ) (hi : i ≤ 9) :
    1041440400 * scaledF i =
      -413047078254720 + 6675900000 * k8row i + 416160 * Wlift i +
      33461480052000000 * (if i = 9 then 1 else 0) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
    i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem diagonal (S : Finset α) (B : Finset (Finset α)) (fit : B ⊆ S.powersetCard 9) :
    pairSum B (fun i => if i = 9 then 1 else 0) = (B.card : ℤ) := by
  unfold pairSum
  have row (X : Finset α) (hx : X ∈ B) : (∑ Y ∈ B, if (X ∩ Y).card = 9 then (1 : ℤ) else 0) = 1 := by
    rw [sum_eq_single_of_mem X hx]
    · simp [(mem_powersetCard.mp (fit hx)).2]
    · intro Y hy hn
      apply ite_eq_right
      intro e
      have eX : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left
        (by rw [e, (mem_powersetCard.mp (fit hx)).2])
      have eY : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right
        (by rw [e, (mem_powersetCard.mp (fit hy)).2])
      exact hn (eY.symm.trans eX)
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul, mul_one]

theorem F_pair_decompose (S : Finset α) (B : Finset (Finset α))
    (fit : B ⊆ S.powersetCard 9) (size : B.card = 2212) :
    1041440400 * pairSum B scaledF =
      -413047078254720 * 2212 * 2212 + 6675900000 * pairSum B k8row +
      416160 * pairSum B Wlift + 33461480052000000 * 2212 := by
  have hD := diagonal S B fit
  rw [size] at hD
  have const : pairSum B (fun _ => (1 : ℤ)) = (2212 : ℤ) * 2212 := by
    unfold pairSum
    simp only [sum_const, nsmul_eq_mul, mul_one, size]
    decide
  have term : 1041440400 * pairSum B scaledF =
      -413047078254720 * pairSum B (fun _ => 1) + 6675900000 * pairSum B k8row +
      416160 * pairSum B Wlift + 33461480052000000 * pairSum B (fun i => if i = 9 then 1 else 0) := by
    unfold pairSum
    simp only [mul_sum, ← sum_add_distrib, mul_one]
    apply sum_congr rfl
    intro X hx
    apply sum_congr rfl
    intro Y _
    apply decomposeF
    rw [← (mem_powersetCard.mp (fit hx)).2]
    exact card_le_card inter_subset_left
  rw [const, hD] at term
  omega

/-- Multiplying the residual and the two positive six-level rows by the
    same integer weight product preserves their exact decomposition. -/
theorem W_pair_decompose (S : Finset α) (B : Finset (Finset α)) :
    416160 * weightedPair (S.powersetCard 6) (w B) W =
      22800375 * weightedPair (S.powersetCard 6) (w B) k4row +
      4015088 * weightedPair (S.powersetCard 6) (w B) k5row +
      6126120 * weightedPair (S.powersetCard 6) (w B) rrow := by
  unfold weightedPair
  simp only [mul_sum, ← sum_add_distrib, ← mul_assoc]
  apply sum_congr rfl
  intro T hT
  apply sum_congr rfl
  intro R _
  have h : (T ∩ R).card ≤ 6 := by
    rw [← (mem_powersetCard.mp hT).2]
    exact card_le_card inter_subset_left
  rw [decomposeW _ h]
  simp only [add_mul]

/-- The double-counting identity at the final prices, scaled by 141635894400000.
    Positivity of the individual forms is proved separately. -/
theorem double_balance (S : Finset α) (B : Finset (Finset α))
    (ground : S.card = 25) (fit : B ⊆ S.powersetCard 9) (size : B.card = 2212) :
    1041440400 * (∑ U ∈ S.powersetCard 5, scaledCost S B U) +
      22800375 * weightedPair (S.powersetCard 6) (w B) k4row +
      4015088 * weightedPair (S.powersetCard 6) (w B) k5row +
      6675900000 * pairSum B k8row +
      6126120 * weightedPair (S.powersetCard 6) (w B) rrow =
      -2338265162862720 := by
  have H1 := sumCostIdentity S B ground fit size
  have H2 := F_pair_decompose S B fit size
  rw [← W_lift S B fit, W_expand S B ground fit size, mul_add, W_pair_decompose S B] at H2
  omega


/-- Coverage makes each six-excess nonnegative. -/
theorem w_nonnegative (S : Finset α) (B : Finset (Finset α))
    (cover : ∀ T ∈ S.powersetCard 6, ∃ C ∈ B, T ⊆ C) (T : Finset α)
    (hT : T ∈ S.powersetCard 6) : 0 ≤ w B T := by
  obtain ⟨C, hc, ht⟩ := cover T hT
  have n : 0 < (B.filter (T ⊆ ·)).card := card_pos.mpr ⟨C, mem_filter.mpr ⟨hc, ht⟩⟩
  unfold w
  rw [degree_card]
  omega

/-- A five-set receives four six-excess units per one g. -/
theorem link_identity (S : Finset α) (B : Finset (Finset α))
    (ground : S.card = 25) (fit : B ⊆ S.powersetCard 9)
    (U : Finset α) (hU : U ∈ S.powersetCard 5) :
    (∑ T ∈ (S.powersetCard 6).filter (U ⊆ ·), w B T) = 4 * g B U := by
  obtain ⟨sub, cv⟩ := mem_powersetCard.mp hU
  have le6 : U.card ≤ 6 := by omega
  have count : ((S.powersetCard 6).filter (U ⊆ ·)).card = 20 := by
    rw [card_filter_powersetCard_subset U S 6 sub le6, ground, cv]
    decide
  have f9 : ∀ C ∈ B, id C ⊆ S := fun C hc => (mem_powersetCard.mp (fit hc)).1
  unfold w g degree
  rw [sum_sub_distrib, through B id (fun _ => (1 : ℤ)) f9 le6,
      sum_const, count, nsmul_eq_mul, mul_sub]
  refine congrArg₂ (· - ·) ?_ (by decide)
  unfold mass
  rw [mul_sum]
  apply sum_congr rfl
  intro C hc
  have cc := (mem_powersetCard.mp (fit hc)).2
  simp only [id_eq, cc, cv, mul_one, mul_ite, mul_zero]
  rfl

theorem g_nonnegative (S : Finset α) (B : Finset (Finset α))
    (ground : S.card = 25) (fit : B ⊆ S.powersetCard 9)
    (cover : ∀ T ∈ S.powersetCard 6, ∃ C ∈ B, T ⊆ C) (U : Finset α)
    (hU : U ∈ S.powersetCard 5) : 0 ≤ g B U := by
  have h : 0 ≤ ∑ T ∈ (S.powersetCard 6).filter (U ⊆ ·), w B T := by
    exact sum_nonneg fun T ht => w_nonnegative S B cover T (mem_filter.mp ht).1
  rw [link_identity S B ground fit U hU] at h
  omega

theorem residual_nonnegative (S : Finset α) (B : Finset (Finset α))
    (cover : ∀ T ∈ S.powersetCard 6, ∃ C ∈ B, T ⊆ C) :
    0 ≤ weightedPair (S.powersetCard 6) (w B) rrow := by
  have hr (i : ℕ) : 0 ≤ rrow i := by
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => decide
      | succ i =>
        cases i with
        | zero => decide
        | succ i => simp [rrow]
  unfold weightedPair
  exact sum_nonneg fun T hT => sum_nonneg fun R hR =>
    mul_nonneg (hr _) (mul_nonneg (w_nonnegative S B cover T hT) (w_nonnegative S B cover R hR))


/-! Physical eight-level overlap bounds. -/
section Eight

variable {S : Finset α} {B : Finset (Finset α)}

def high (S : Finset α) (B : Finset (Finset α)) : Finset (Finset α) :=
  (S.powersetCard 8).filter (fun D => 13 ≤ degree B D)

/-- Monotonicity of block degrees is just filter inclusion. -/
theorem degree_mono {X Y : Finset α} (sub : X ⊆ Y) :
    degree B Y ≤ degree B X := by
  rw [degree_card, degree_card]
  have h : (B.filter (Y ⊆ ·)) ⊆ B.filter (X ⊆ ·) := by
    intro C hc
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1, Finset.Subset.trans sub (mem_filter.mp hc).2⟩
  exact_mod_cast card_le_card h

theorem degree_nonneg (X : Finset α) : 0 ≤ degree B X := by rw [degree_card]; omega

theorem degree8_cap (ground : S.card = 25) (fit : B ⊆ S.powersetCard 9)
    {D : Finset α} (hD : D ∈ S.powersetCard 8) : degree B D ≤ 17 := by
  obtain ⟨sub, cd⟩ := mem_powersetCard.mp hD
  rw [degree_card]
  have h : (B.filter (D ⊆ ·)) ⊆ (S.powersetCard 9).filter (D ⊆ ·) := by
    exact filter_subset_filter _ fit
  have bound := card_le_card h
  rw [card_filter_powersetCard_subset D S 9 sub (by omega), ground, cd,
    show Nat.choose (25-8) (9-8) = 17 by decide] at bound
  omega

/-- Sum the degrees of all eight-supersets of a five-set. -/
theorem degree8_through (fit : B ⊆ S.powersetCard 9) {U : Finset α}
    (hU : U ∈ S.powersetCard 5) :
    (∑ D ∈ (S.powersetCard 8).filter (U ⊆ ·), degree B D) = 4 * degree B U := by
  have cu := (mem_powersetCard.mp hU).2
  have f9 : ∀ C ∈ B, id C ⊆ S := fun C hc => (mem_powersetCard.mp (fit hc)).1
  unfold degree
  rw [through B id (fun _ => (1 : ℤ)) f9 (j := 8) (by omega)]
  unfold mass
  rw [mul_sum]
  apply sum_congr rfl
  intro C hc
  have cc := (mem_powersetCard.mp (fit hc)).2
  simp only [id_eq, cc, cu, mul_one, mul_ite, mul_zero]
  rfl

def highThrough (S : Finset α) (B : Finset (Finset α)) (U : Finset α) :=
  (high S B).filter (U ⊆ ·)

/-- All high D through U have total degree surplus at most four times g_U. -/
theorem high_surplus (fit : B ⊆ S.powersetCard 9) {U : Finset α}
    (hU : U ∈ S.powersetCard 5) (gn : 0 ≤ g B U) :
    (∑ D ∈ highThrough S B U, (degree B D - 5)) ≤ 4 * g B U := by
  let H := highThrough S B U
  by_cases four : 4 ≤ H.card
  · have sub : H ⊆ (S.powersetCard 8).filter (U ⊆ ·) := by
      intro D hD
      rcases mem_filter.mp hD with ⟨hD,hu⟩
      exact mem_filter.mpr ⟨(mem_filter.mp hD).1,hu⟩
    have bound : (∑ D ∈ H, degree B D) ≤ ∑ D ∈ (S.powersetCard 8).filter (U ⊆ ·), degree B D :=
      sum_le_sum_of_subset_of_nonneg sub (fun D _ _ => degree_nonneg (B := B) D)
    rw [degree8_through fit hU] at bound
    change (∑ D ∈ H, (degree B D - 5)) ≤ _
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold g
    omega
  · have term (D : Finset α) (hD : D ∈ H) : degree B D - 5 ≤ g B U := by
      have hx := degree_mono (B := B) (mem_filter.mp hD).2
      unfold g
      omega
    have h := sum_le_sum term
    rw [sum_const, nsmul_eq_mul] at h
    have card4 : (H.card : ℤ) ≤ 4 := by omega
    exact h.trans (mul_le_mul_of_nonneg_right card4 gn)

/-- Distinct eight-sets contained in the same nine-set share exactly seven labels. -/
theorem shared_seven {D E C : Finset α} (d : D.card = 8) (e : E.card = 8)
    (c : C.card = 9) (de : D ≠ E) (hd : D ⊆ C) (he : E ⊆ C) :
    (D ∩ E).card = 7 := by
  have hu : D ∪ E ⊆ C := union_subset hd he
  have u := card_le_card hu
  have h := card_union_add_card_inter D E
  have lt : (D ∩ E).card < 8 := by
    apply Nat.lt_of_not_ge
    intro hi
    have eD : D ∩ E = D := eq_of_subset_of_card_le inter_subset_left (by omega)
    have eE : D ∩ E = E := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact de (eD.symm.trans eE)
  omega

/-- At most one nine-member block can contain both distinct eight-sets. -/
theorem shared_unique (fit : B ⊆ S.powersetCard 9) {D E : Finset α}
    (d : D.card = 8) (e : E.card = 8) (de : D ≠ E) :
    degree B (D ∪ E) ≤ 1 := by
  rw [degree_card]
  let H := B.filter ((D ∪ E) ⊆ ·)
  change (H.card : ℤ) ≤ 1
  by_cases h : H.Nonempty
  · obtain ⟨C,hC⟩ := h
    have hc := mem_filter.mp hC
    have c := (mem_powersetCard.mp (fit hc.1)).2
    have seven := shared_seven d e c de (Finset.Subset.trans subset_union_left hc.2)
      (Finset.Subset.trans subset_union_right hc.2)
    have nine : (D ∪ E).card = 9 := by have hh := card_union_add_card_inter D E; omega
    have one : H ⊆ {D ∪ E} := by
      intro X hx
      have x := mem_filter.mp hx
      have cx := (mem_powersetCard.mp (fit x.1)).2
      exact mem_singleton.mpr (eq_of_subset_of_card_le x.2 (by omega)).symm
    have hcard := card_le_card one
    rw [card_singleton] at hcard
    omega
  · have hz : H = ∅ := not_nonempty_iff_eq_empty.mp h
    rw [hz, card_empty]
    decide

/-- Fix a six-set T in D and a block C through T but not D. At most two
    eight-neighbors E of D contained in C also contain T. -/
theorem neighbor_choices {D T C : Finset α} (d : D.card = 8) (_t : T.card = 6)
    (c : C.card = 9) (_td : T ⊆ D) (_tc : T ⊆ C) (miss : ¬ D ⊆ C) :
    (((C.powersetCard 8).filter (fun E => T ⊆ E ∧ (D ∩ E).card = 7)).card ≤ 2) := by
  let F := (C.powersetCard 8).filter (fun E => T ⊆ E ∧ (D ∩ E).card = 7)
  have cap : (D ∩ C).card ≤ 7 := by
    have h := card_le_card (inter_subset_left : D ∩ C ⊆ D)
    by_contra hn
    have eq : D ∩ C = D := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact miss (fun x hx => (mem_inter.mp (eq.symm ▸ hx)).2)
  by_cases h : F.Nonempty
  · obtain ⟨E,hE⟩ := h
    have he := mem_filter.mp hE
    have ec := (mem_powersetCard.mp he.1).1
    have es : D ∩ E ⊆ D ∩ C := fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, ec (mem_inter.mp hx).2⟩
    have ee := card_le_card es
    have dc : (D ∩ C).card = 7 := by have hh := he.2.2; omega
    have sub : F ⊆ (C.powersetCard 8).filter ((D ∩ C) ⊆ ·) := by
      intro X hx
      have hx' := mem_filter.mp hx
      have xc := (mem_powersetCard.mp hx'.1).1
      have xs : D ∩ X ⊆ D ∩ C := fun x hxx => mem_inter.mpr ⟨(mem_inter.mp hxx).1, xc (mem_inter.mp hxx).2⟩
      have eq : D ∩ X = D ∩ C := eq_of_subset_of_card_le xs (by rw [dc,hx'.2.2])
      exact mem_filter.mpr ⟨hx'.1, fun x hxx => (mem_inter.mp (eq.symm ▸ hxx)).2⟩
    have bound := card_le_card sub
    rw [card_filter_powersetCard_subset _ _ _ inter_subset_right (by omega), c, dc,
      show Nat.choose (9-7) (8-7) = 2 by decide] at bound
    exact bound
  · change F.card ≤ 2
    rw [show F = ∅ from not_nonempty_iff_eq_empty.mp h, card_empty]
    omega

/-- High eight-sets intersecting D in exactly seven labels. -/
def neighbors (S : Finset α) (B : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  (high S B).filter (fun E => (D ∩ E).card = 7)

/-- Degree restricted to blocks missing at least one label of D. -/
def missing (B : Finset (Finset α)) (D X : Finset α) : ℤ :=
  ((B.filter (fun C => X ⊆ C ∧ ¬ D ⊆ C)).card : ℤ)

theorem missing_sum (D X : Finset α) :
    missing B D X = ∑ C ∈ B, if X ⊆ C ∧ ¬ D ⊆ C then (1 : ℤ) else 0 := by
  unfold missing
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem missing_diff (D X : Finset α) :
    missing B D X = degree B X - degree B (D ∪ X) := by
  rw [degree_card, degree_card, missing_sum]
  -- Work through indicator functions rather than subtraction of natural cardinals.
  have a : ((B.filter (X ⊆ ·)).card : ℤ) =
      ∑ C ∈ B, if X ⊆ C then (1 : ℤ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have b : ((B.filter ((D ∪ X) ⊆ ·)).card : ℤ) =
      ∑ C ∈ B, if D ∪ X ⊆ C then (1 : ℤ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [a,b, ← sum_sub_distrib]
  apply sum_congr rfl
  intro C _
  by_cases x : X ⊆ C
  · by_cases d : D ⊆ C
    · simp [x, d, union_subset d x]
    · have ne : ¬ D ∪ X ⊆ C := fun h => d (Finset.Subset.trans subset_union_left h)
      simp [x, d, ne]
  · have ne : ¬ D ∪ X ⊆ C := fun h => x (Finset.Subset.trans subset_union_right h)
    simp [x, ne]

private theorem six_overlap (D E : Finset α) :
    ((D.powersetCard 6).filter (· ⊆ E)) = (D ∩ E).powersetCard 6 := by
  ext T
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨fun x hx => mem_inter.mpr ⟨h.1.1 hx,h.2 hx⟩,h.1.2⟩,
    fun h => ⟨⟨Finset.Subset.trans h.1 inter_subset_left,h.2⟩,
      Finset.Subset.trans h.1 inter_subset_right⟩⟩

/-- For fixed T,C the number of selected neighbors of D contributing
    is at most two. This uses the actual physical choices, not an assumed cap. -/
private theorem neighbor_count (fit : B ⊆ S.powersetCard 9) {D T C : Finset α}
    (d : D.card = 8) (hT : T ∈ D.powersetCard 6) (hC : C ∈ B)
    (tc : T ⊆ C) (miss : ¬ D ⊆ C) :
    ((neighbors S B D).filter (fun E => T ⊆ E ∧ E ⊆ C)).card ≤ 2 := by
  obtain ⟨td,t⟩ := mem_powersetCard.mp hT
  have c := (mem_powersetCard.mp (fit hC)).2
  have sub : (neighbors S B D).filter (fun E => T ⊆ E ∧ E ⊆ C) ⊆
      (C.powersetCard 8).filter (fun E => T ⊆ E ∧ (D ∩ E).card = 7) := by
    intro E he
    obtain ⟨he,te,ec⟩ := mem_filter.mp he
    obtain ⟨he,inter⟩ := mem_filter.mp he
    have he8 := (mem_filter.mp he).1
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ec,(mem_powersetCard.mp he8).2⟩,te,inter⟩
  exact (card_le_card sub).trans (neighbor_choices d t c td tc miss)

/-- Each neighboring high eight-set supplies seven common six-faces
    and loses at most one common block. Every T/block pair is used at most twice. -/
theorem neighbor_surplus (S : Finset α) (B : Finset (Finset α))
    (fit : B ⊆ S.powersetCard 9) {D : Finset α} (d : D.card = 8) :
    2 * (∑ T ∈ D.powersetCard 6, w B T) ≥
      56 * (degree B D - 1) +
      7 * ∑ E ∈ neighbors S B D, (degree B E - 1) := by
  let H := neighbors S B D
  let L := D.powersetCard 6
  have pairLower : 7 * (∑ E ∈ H, (degree B E - 1)) ≤
      ∑ E ∈ H, ∑ T ∈ L, if T ⊆ E then missing B D E else 0 := by
    rw [mul_sum]
    apply sum_le_sum
    intro E he
    have hE := mem_filter.mp he
    have ec := (mem_powersetCard.mp (mem_filter.mp hE.1).1).2
    have ne : D ≠ E := by
      intro eq
      subst E
      rw [inter_self, d] at hE
      omega
    have uniq := shared_unique fit d ec ne
    have missLower : degree B E - 1 ≤ missing B D E := by
      rw [missing_diff]
      omega
    rw [← sum_filter]
    change _ ≤ ∑ T ∈ (D.powersetCard 6).filter (· ⊆ E), _
    rw [six_overlap, sum_const, nsmul_eq_mul, card_powersetCard, hE.2]
    have coeff : (Nat.choose 7 6 : ℤ) = 7 := by decide
    rw [coeff]
    exact mul_le_mul_of_nonneg_left missLower (by decide)
  have rearrange :
      (∑ E ∈ H, ∑ T ∈ L, if T ⊆ E then missing B D E else 0) =
        ∑ T ∈ L, ∑ C ∈ B,
          if T ⊆ C ∧ ¬ D ⊆ C then
            (((H.filter (fun E => T ⊆ E ∧ E ⊆ C)).card : ℤ)) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro T _
    simp only [missing_sum]
    have lift (E : Finset α) :
        (if T ⊆ E then (∑ C ∈ B, if E ⊆ C ∧ ¬ D ⊆ C then (1 : ℤ) else 0) else 0) =
        ∑ C ∈ B, if T ⊆ E ∧ E ⊆ C ∧ ¬ D ⊆ C then 1 else 0 := by
      by_cases he : T ⊆ E
      · simp [he]
      · simp [he]
    simp only [lift]
    rw [sum_comm]
    apply sum_congr rfl
    intro C _
    by_cases h : T ⊆ C ∧ ¬ D ⊆ C
    · rw [ite_eq_left h]
      have hh := h.2
      simp only [hh, not_false_eq_true, and_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right h]
      apply sum_eq_zero
      intro E _
      exact ite_eq_right fun hE => h ⟨Finset.Subset.trans hE.1 hE.2.1, hE.2.2⟩
  rw [rearrange] at pairLower
  have pairUpper :
      (∑ T ∈ L, ∑ C ∈ B,
          if T ⊆ C ∧ ¬ D ⊆ C then
            (((H.filter (fun E => T ⊆ E ∧ E ⊆ C)).card : ℤ)) else 0) ≤
      2 * ∑ T ∈ L, missing B D T := by
    rw [mul_sum]
    apply sum_le_sum
    intro T hT
    rw [missing_sum, mul_sum]
    apply sum_le_sum
    intro C hC
    by_cases h : T ⊆ C ∧ ¬ D ⊆ C
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
      have bound := neighbor_count fit d hT hC h.1 h.2
      exact_mod_cast bound
    · simp [h]
  have main := pairLower.trans pairUpper
  have eqMissing : (∑ T ∈ L, missing B D T) = (∑ T ∈ L, w B T) - 28 * (degree B D - 1) := by
    unfold w
    simp only [missing_diff]
    have ht (T : Finset α) (hT : T ∈ L) : D ∪ T = D := union_eq_left.mpr (mem_powersetCard.mp hT).1
    rw [sum_congr rfl (fun T hT => congrArg (degree B T - degree B ·) (ht T hT))]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have cardL : L.card = 28 := by dsimp [L]; rw [card_powersetCard, d]; decide
    rw [cardL]
    omega
  rw [eqMissing] at main
  change 2 * (∑ T ∈ L, w B T) ≥ 56 * (degree B D - 1) + 7 * ∑ E ∈ H, (degree B E - 1)
  omega



/-! A deterministic substitute for randomized selection, on integer weights
    q/Q ∈ [0,1]. No probabilities or expectation axioms are needed. -/
def offWeight {β : Type*} [DecidableEq β] (F : Finset β) (q : β → ℤ) : ℤ :=
  ∑ X ∈ F, ∑ Y ∈ F, if X = Y then 0 else q X * q Y

private theorem off_nonneg {β : Type*} [DecidableEq β] (F : Finset β) (q : β → ℤ)
    (qn : ∀ X ∈ F, 0 ≤ q X) : 0 ≤ offWeight F q := by
  unfold offWeight
  apply sum_nonneg
  intro X hx
  apply sum_nonneg
  intro Y hy
  by_cases h : X = Y
  · simp [h]
  · simp only [h, ite_false]
    exact mul_nonneg (qn X hx) (qn Y hy)

private theorem off_insert {β : Type*} [DecidableEq β] (F : Finset β) (q : β → ℤ)
    (a : β) (ha : a ∉ F) :
    offWeight (insert a F) q = offWeight F q + 2 * q a * (∑ X ∈ F, q X) := by
  unfold offWeight
  simp only [sum_insert ha, sum_add_distrib]
  have arow : (∑ Y ∈ F, if a = Y then 0 else q a * q Y) = q a * ∑ Y ∈ F, q Y := by
    rw [mul_sum]
    apply sum_congr rfl
    intro Y hY
    have ne : a ≠ Y := fun h => ha (h.symm ▸ hY)
    simp [ne]
  have bcol : (∑ X ∈ F, if X = a then 0 else q X * q a) =
      (∑ X ∈ F, q X) * q a := by
    rw [sum_mul]
    apply sum_congr rfl
    intro X hX
    have ne : X ≠ a := fun h => ha (h ▸ hX)
    simp [ne]
  simp only [ite_true, zero_add]
  rw [arow,bcol,mul_comm (∑ X ∈ F, q X) (q a), show (2 : ℤ) * q a = q a + q a by omega, add_mul]
  omega

/-- Twice the first Bonferroni bound for weights in [0,Q]. The induction
    handles total weight below Q by multiplying two nonnegative deficits. -/
theorem weighted_bonferroni {β : Type*} [DecidableEq β] (F : Finset β)
    (q : β → ℤ) (Q : ℤ) (qp : 0 ≤ Q)
    (qbound : ∀ X ∈ F, 0 ≤ q X ∧ q X ≤ Q) :
    2 * Q * (∑ X ∈ F, q X) ≤ 2 * Q * Q + offWeight F q := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [sum_empty, mul_zero, offWeight, add_zero]
    exact mul_nonneg (mul_nonneg (by decide) qp) qp
  | @insert a F ha ih =>
    have qa := qbound a (mem_insert_self _ _)
    have hF : ∀ X ∈ F, 0 ≤ q X ∧ q X ≤ Q := fun X hx => qbound X (mem_insert_of_mem hx)
    have lower := ih hF
    let t := ∑ X ∈ F, q X
    change 2 * Q * t ≤ 2 * Q * Q + offWeight F q at lower
    have off := off_nonneg F q (fun X hx => (hF X hx).1)
    rw [sum_insert ha, off_insert F q a ha]
    change 2 * Q * (q a + t) ≤ 2 * Q * Q + (offWeight F q + 2 * q a * t)
    by_cases h : Q ≤ t
    · have hx := mul_le_mul_of_nonneg_left h (mul_nonneg (show (0:ℤ) ≤ 2 by decide) qa.1)
      simp only [mul_add]
      have hy : 2 * Q * q a = 2 * q a * Q := by ac_rfl
      omega
    · have hp := mul_nonneg (sub_nonneg.mpr qa.2) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))
      simp only [sub_mul, mul_sub] at hp
      simp only [mul_add]
      have hc : 2 * Q * q a = 2 * (q a * Q) := by ac_rfl
      have ht : 2 * Q * t = 2 * (Q * t) := by ac_rfl
      have hQ : 2 * Q * Q = 2 * (Q * Q) := by ac_rfl
      have ha' : 2 * q a * t = 2 * (q a * t) := by ac_rfl
      omega

/-- Incidence of a physical block with the family highThrough. -/
def blockHigh (S : Finset α) (B : Finset (Finset α)) (U C : Finset α) :=
  (highThrough S B U).filter (· ⊆ C)

/-- All orders of distinct D,E with a common actual block. -/
def sharedWeight (B H : Finset (Finset α)) (q : Finset α → ℤ) : ℤ :=
  ∑ D ∈ H, ∑ E ∈ H, if D ≠ E then degree B (D ∪ E) * (q D * q E) else 0



theorem high_weight_incidence (U : Finset α) (q : Finset α → ℤ) :
    (∑ C ∈ B.filter (U ⊆ ·), ∑ D ∈ blockHigh S B U C, q D) =
      ∑ D ∈ highThrough S B U, q D * degree B D := by
  let H := highThrough S B U
  have extend (C : Finset α) :
      (if U ⊆ C then ∑ D ∈ blockHigh S B U C, q D else 0) =
        ∑ D ∈ H, if D ⊆ C then q D else 0 := by
    by_cases u : U ⊆ C
    · rw [ite_eq_left u]
      unfold blockHigh
      rw [sum_filter]
    · rw [ite_eq_right u]
      symm
      apply sum_eq_zero
      intro D hD
      have ud := (mem_filter.mp hD).2
      exact ite_eq_right (fun dc => u (Finset.Subset.trans ud dc))
  rw [sum_filter]
  simp only [extend]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [degree_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

private theorem off_filter (H : Finset (Finset α)) (C : Finset α) (q : Finset α → ℤ) :
    offWeight (H.filter (· ⊆ C)) q =
      ∑ D ∈ H, ∑ E ∈ H, if D ≠ E ∧ D ∪ E ⊆ C then q D * q E else 0 := by
  unfold offWeight
  rw [sum_filter]
  apply sum_congr rfl
  intro D _
  by_cases d : D ⊆ C
  · rw [ite_eq_left d, sum_filter]
    apply sum_congr rfl
    intro E _
    by_cases e : E ⊆ C
    · by_cases de : D = E
      · simp [e,de]
      · simp [e,de,union_subset d e]
    · have ne : ¬ D ∪ E ⊆ C := fun h => e (Finset.Subset.trans subset_union_right h)
      simp [e,ne]
  · rw [ite_eq_right d]
    symm
    apply sum_eq_zero
    intro E _
    exact ite_eq_right fun h => d (Finset.Subset.trans subset_union_left h.2)

theorem shared_weight_incidence (U : Finset α) (q : Finset α → ℤ) :
    (∑ C ∈ B.filter (U ⊆ ·), offWeight (blockHigh S B U C) q) =
      sharedWeight B (highThrough S B U) q := by
  let H := highThrough S B U
  have extend (C : Finset α) :
      (if U ⊆ C then offWeight (blockHigh S B U C) q else 0) =
      ∑ D ∈ H, ∑ E ∈ H, if D ≠ E ∧ D ∪ E ⊆ C then q D * q E else 0 := by
    by_cases h : U ⊆ C
    · rw [ite_eq_left h]
      exact off_filter H C q
    · rw [ite_eq_right h]
      symm
      apply sum_eq_zero
      intro D hd
      apply sum_eq_zero
      intro E _
      exact ite_eq_right fun he => h
        (Finset.Subset.trans (mem_filter.mp hd).2
          (Finset.Subset.trans subset_union_left he.2))
  unfold sharedWeight
  rw [sum_filter]
  simp only [extend]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [sum_comm]
  apply sum_congr rfl
  intro E _
  by_cases ne : D ≠ E
  · rw [ite_eq_left ne]
    rw [degree_card, ← sum_filter, sum_const, nsmul_eq_mul]
    simp [ne]
  · simp [ne]

/-- Physical weighted surplus at each five-set, with common block overlaps.
    q/Q represents the probability used conventionally. This is an exact
    deterministic inequality, using the ordered-pair form. -/
theorem weighted_high_surplus (S : Finset α) (B : Finset (Finset α)) (U : Finset α)
    (q : Finset α → ℤ) (Q : ℤ) (qp : 0 ≤ Q) (gn : 0 ≤ g B U)
    (qbound : ∀ D ∈ high S B, 0 ≤ q D ∧ q D ≤ Q) :
    2 * Q * (∑ D ∈ highThrough S B U, q D * (degree B D - 5)) ≤
      2 * Q * Q * g B U + sharedWeight B (highThrough S B U) q := by
  let H := highThrough S B U
  let t := ∑ D ∈ H, q D
  let Z := sharedWeight B H q
  have qH (D : Finset α) (hd : D ∈ H) := qbound D (mem_filter.mp hd).1
  have hn : 0 ≤ Z := by
    unfold Z sharedWeight
    apply sum_nonneg
    intro D hd
    apply sum_nonneg
    intro E he
    split
    · exact mul_nonneg (degree_nonneg _ ) (mul_nonneg (qH D hd).1 (qH E he).1)
    · decide
  change 2 * Q * (∑ D ∈ H, q D * (degree B D - 5)) ≤ 2 * Q * Q * g B U + Z
  by_cases big : Q ≤ t
  · have bound : (∑ C ∈ B.filter (U ⊆ ·), 2 * Q * (∑ D ∈ blockHigh S B U C, q D)) ≤
        ∑ C ∈ B.filter (U ⊆ ·), (2 * Q * Q + offWeight (blockHigh S B U C) q) := by
      apply sum_le_sum
      intro C _
      exact weighted_bonferroni _ q Q qp (fun D hd => qH D (mem_filter.mp hd).1)
    rw [← mul_sum, high_weight_incidence, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← degree_card, shared_weight_incidence] at bound
    change 2 * Q * (∑ D ∈ H, q D * degree B D) ≤ degree B U * (2 * Q * Q) + Z at bound
    have shift : (∑ D ∈ H, q D * (degree B D - 5)) =
        (∑ D ∈ H, q D * degree B D) - 5 * t := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      unfold t
      rw [mul_comm (∑ D ∈ H, q D) 5]
    rw [shift, mul_sub]
    have h := mul_le_mul_of_nonneg_left big (mul_nonneg (show (0:ℤ) ≤ 10 by decide) qp)
    have eq1 : degree B U * (2 * Q * Q) = (2 * Q * Q) * degree B U := mul_comm _ _
    have eq2 : 2 * Q * (5 * t) = (10 * Q) * t := by
      calc
        _ = (5 * 2) * Q * t := by ac_rfl
        _ = _ := rfl
    have eq3 : (2 * Q * Q) * g B U = (2 * Q * Q) * degree B U - (10 * Q) * Q := by
      unfold g
      rw [mul_sub]
      congr 1
      calc
        _ = (5 * 2) * Q * Q := by ac_rfl
        _ = _ := rfl
    rw [eq1] at bound
    rw [eq2,eq3]
    omega
  · have per (D : Finset α) (hd : D ∈ H) : q D * (degree B D - 5) ≤ q D * g B U := by
      have h := degree_mono (B := B) (mem_filter.mp hd).2
      exact mul_le_mul_of_nonneg_left (by unfold g; omega) (qH D hd).1
    have bound := sum_le_sum per
    rw [← sum_mul] at bound
    change _ ≤ t * g B U at bound
    have small : t ≤ Q := by omega
    have bh := bound.trans (mul_le_mul_of_nonneg_right small gn)
    have hh := mul_le_mul_of_nonneg_left bh (mul_nonneg (show (0:ℤ) ≤ 2 by decide) qp)
    rw [← mul_assoc] at hh
    omega


/-- All orderings of shared-block products over all five-anchors turn into
    21 times their product over high eight-sets. -/
theorem shared_aggregate (S : Finset α) (B : Finset (Finset α)) (q : Finset α → ℤ)
    (fit : B ⊆ S.powersetCard 9) :
    (∑ U ∈ S.powersetCard 5, sharedWeight B (highThrough S B U) q) =
      21 * sharedWeight B (high S B) q := by
  let H := high S B
  have localEq (U : Finset α) :
      sharedWeight B (highThrough S B U) q =
        ∑ D ∈ H, ∑ E ∈ H, if U ⊆ D ∩ E ∧ D ≠ E then degree B (D ∪ E) * (q D * q E) else 0 := by
    unfold sharedWeight highThrough
    rw [sum_filter]
    apply sum_congr rfl
    intro D _
    by_cases hd : U ⊆ D
    · rw [ite_eq_left hd, sum_filter]
      apply sum_congr rfl
      intro E _
      by_cases he : U ⊆ E
      · have sub : U ⊆ D ∩ E := fun x hx => mem_inter.mpr ⟨hd hx,he hx⟩
        simp [he,sub]
      · have no : ¬ U ⊆ D ∩ E := fun h => he (Finset.Subset.trans h inter_subset_right)
        simp [he,no]
    · rw [ite_eq_right hd]
      symm
      apply sum_eq_zero
      intro E _
      exact ite_eq_right fun h => hd (Finset.Subset.trans h.1 inter_subset_left)
  simp only [localEq]
  rw [sum_comm]
  unfold sharedWeight
  rw [mul_sum]
  apply sum_congr rfl
  intro D hd
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro E he
  by_cases h : D ≠ E
  · rw [ite_eq_left h]
    rw [← sum_filter]
    have cut : (S.powersetCard 5).filter (fun U => U ⊆ D ∩ E ∧ D ≠ E) = (D ∩ E).powersetCard 5 := by
      have sub : D ∩ E ⊆ S := Finset.Subset.trans inter_subset_left (mem_powersetCard.mp (mem_filter.mp hd).1).1
      ext U
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h' => ⟨h'.2.1,h'.1.2⟩, fun h' => ⟨⟨Finset.Subset.trans h'.1 sub,h'.2⟩,h'.1,h⟩⟩
    rw [cut, sum_const, nsmul_eq_mul, card_powersetCard]
    by_cases hz : degree B (D ∪ E) = 0
    · simp [hz]
    · have npos : 0 < degree B (D ∪ E) := by have hn := degree_nonneg (B := B) (D ∪ E); omega
      rw [degree_card] at npos
      have cpos : 0 < (B.filter ((D ∪ E) ⊆ ·)).card := by omega
      obtain ⟨C,hC⟩ := card_pos.mp cpos
      have hc := mem_filter.mp hC
      have d := (mem_powersetCard.mp (mem_filter.mp hd).1).2
      have e := (mem_powersetCard.mp (mem_filter.mp he).1).2
      have seven := shared_seven d e (mem_powersetCard.mp (fit hc.1)).2 h
        (Finset.Subset.trans subset_union_left hc.2) (Finset.Subset.trans subset_union_right hc.2)
      rw [seven]
      rfl
  · simp [h]

theorem high_weight_aggregate (S : Finset α) (B : Finset (Finset α)) (q : Finset α → ℤ) :
    (∑ U ∈ S.powersetCard 5, ∑ D ∈ highThrough S B U, q D * (degree B D - 5)) =
      56 * ∑ D ∈ high S B, q D * (degree B D - 5) := by
  unfold highThrough
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro D hd
  have hD := (mem_powersetCard.mp (mem_filter.mp hd).1)
  rw [← sum_filter]
  have cut : (S.powersetCard 5).filter (· ⊆ D) = D.powersetCard 5 := by
    ext U
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨Finset.Subset.trans h.1 hD.1,h.2⟩,h.1⟩⟩
  rw [cut,sum_const,nsmul_eq_mul,card_powersetCard,hD.2]
  rfl

/-- The global overlap correction for any integer normalized q/Q.
    This directly implies the weighted random-selection bound after
    substituting the two rational price lists, using all ordered pairs. -/
theorem high_overlap_global (S : Finset α) (B : Finset (Finset α))
    (q : Finset α → ℤ) (Q : ℤ) (qp : 0 ≤ Q) (ground : S.card = 25)
    (fit : B ⊆ S.powersetCard 9) (size : B.card = 2212)
    (cover : ∀ T ∈ S.powersetCard 6, ∃ C ∈ B, T ⊆ C)
    (qbound : ∀ D ∈ high S B, 0 ≤ q D ∧ q D ≤ Q) :
    112 * Q * (∑ D ∈ high S B, q D * (degree B D - 5)) ≤
      2 * Q * Q * 13062 + 21 * sharedWeight B (high S B) q := by
  have h := sum_le_sum (fun U hU => weighted_high_surplus S B U q Q qp
    (g_nonnegative S B ground fit cover U hU) qbound)
  simp only [← mul_sum, sum_add_distrib] at h
  rw [high_weight_aggregate, (excess_total S B ground fit size).1, shared_aggregate S B q fit] at h
  have scale : 112 * Q * (∑ D ∈ high S B, q D * (degree B D - 5)) =
      2 * Q * (56 * ∑ D ∈ high S B, q D * (degree B D - 5)) := by
    calc
      _ = (56 * 2) * Q * (∑ D ∈ high S B, q D * (degree B D - 5)) := rfl
      _ = _ := by ac_rfl
  exact scale.le.trans h


/-- The crude total surplus bound across high eight-sets. -/
theorem high_surplus_global (S : Finset α) (B : Finset (Finset α))
    (ground : S.card = 25) (fit : B ⊆ S.powersetCard 9) (size : B.card = 2212)
    (cover : ∀ T ∈ S.powersetCard 6, ∃ C ∈ B, T ⊆ C) :
    56 * (∑ D ∈ high S B, (degree B D - 5)) ≤ 4 * 13062 := by
  have h := sum_le_sum (fun U hU => high_surplus fit hU
    (g_nonnegative S B ground fit cover U hU))
  have eq := high_weight_aggregate S B (fun _ => (1 : ℤ))
  simp only [one_mul] at eq
  rw [eq, ← mul_sum, (excess_total S B ground fit size).1] at h
  exact h


/-- Ratio factors 11880/(j-5) for degrees 13 through 17. -/
def ratioFactor (j : ℤ) : ℤ :=
  if j = 13 then 1485 else if j = 14 then 1320 else if j = 15 then 1188 else
  if j = 16 then 1080 else 990

theorem ratio_factor_exact (j : ℤ) (lo : 13 ≤ j) (hi : j ≤ 17) :
    ratioFactor j * (j - 5) = 11880 ∧ 0 ≤ ratioFactor j ∧ ratioFactor j ≤ 1485 := by
  have h : j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

/-- A deterministic version of the two useful price-list overlap bounds.
    Prices are in hundredths and c = 80 (y) or c = 20 (z). The right side
    uses ordered adjacent pairs: nine ordered products = eighteen unordered. -/
theorem scaled_price_overlap (S : Finset α) (B : Finset (Finset α))
    (p : Finset α → ℤ) (c W0 : ℤ)
    (price : (c = 80 ∧ W0 = 6220) ∨ (c = 20 ∧ W0 = 1555))
    (ground : S.card = 25) (fit : B ⊆ S.powersetCard 9) (size : B.card = 2212)
    (cover : ∀ T ∈ S.powersetCard 6, ∃ C ∈ B, T ⊆ C)
    (pbound : ∀ D ∈ high S B, 0 ≤ p D ∧ 3 * p D ≤ c * (degree B D - 5)) :
    let Y := ∑ D ∈ high S B, p D
    Y ≤ 4 * W0 ∧ Y*Y ≤ Y*W0 + 9 * sharedWeight B (high S B) p := by
  let H := high S B
  let Y := ∑ D ∈ H, p D
  let Q := 3960*c
  let q (D : Finset α) := ratioFactor (degree B D) * p D
  let P := sharedWeight B H p
  have cn : 0 ≤ c := by rcases price with h | h <;> omega
  have Qn : 0 ≤ Q := by unfold Q; omega
  have deg (D : Finset α) (hd : D ∈ H) :
      13 ≤ degree B D ∧ degree B D ≤ 17 :=
    ⟨(mem_filter.mp hd).2,degree8_cap ground fit (mem_filter.mp hd).1⟩
  have bound (D : Finset α) (hd : D ∈ H) :
      0 ≤ q D ∧ q D ≤ Q ∧ q D ≤ 1485*p D ∧
      q D * (degree B D - 5) = 11880*p D := by
    have hh := ratio_factor_exact _ (deg D hd).1 (deg D hd).2
    have pp := pbound D hd
    refine ⟨mul_nonneg hh.2.1 pp.1,?_,mul_le_mul_of_nonneg_right hh.2.2 pp.1,?_⟩
    · have jcases : degree B D = 13 ∨ degree B D = 14 ∨ degree B D = 15 ∨
          degree B D = 16 ∨ degree B D = 17 := by have h := deg D hd; omega
      unfold q Q
      rcases jcases with h | h | h | h | h <;> rw [h] at pp ⊢ <;>
        simp [ratioFactor] <;> omega
    · unfold q
      rw [mul_right_comm,hh.1]
  have qbound (D : Finset α) (hd : D ∈ H) : 0 ≤ q D ∧ q D ≤ Q :=
    ⟨(bound D hd).1,(bound D hd).2.1⟩
  have Ynonneg : 0 ≤ Y := sum_nonneg (fun D hd => (pbound D hd).1)
  have Pnonneg : 0 ≤ P := by
    unfold P sharedWeight
    refine sum_nonneg fun D hd => sum_nonneg fun E he => ?_
    split
    · exact mul_nonneg (degree_nonneg _) (mul_nonneg (pbound D hd).1 (pbound E he).1)
    · decide
  have sharedBound : sharedWeight B H q ≤ 2205225 * P := by
    unfold P sharedWeight
    simp only [mul_sum]
    apply sum_le_sum
    intro D hd
    apply sum_le_sum
    intro E he
    by_cases h : D ≠ E
    · rw [ite_eq_left h, ite_eq_left h]
      have p1 := mul_le_mul (bound D hd).2.2.1 (bound E he).2.2.1
        (bound E he).1 (mul_nonneg (by decide) (pbound D hd).1)
      have p2 := mul_le_mul_of_nonneg_left p1 (degree_nonneg (B := B) (D ∪ E))
      have qa : (1485 * p D) * (1485 * p E) = 2205225 * (p D * p E) := by
        calc
          _ = (1485*1485)*(p D*p E) := by ac_rfl
          _ = _ := rfl
      rw [qa] at p2
      exact p2.trans (by rw [mul_left_comm])
    · simp [h]
  have first := high_overlap_global S B q Q Qn ground fit size cover qbound
  have eqSum : (∑ D ∈ H, q D * (degree B D - 5)) = 11880 * Y := by
    unfold Y
    rw [mul_sum]
    exact sum_congr rfl fun D hd => (bound D hd).2.2.2
  change 112 * Q * (∑ D ∈ H, q D * (degree B D - 5)) ≤
    2 * Q * Q * 13062 + 21 * sharedWeight B H q at first
  rw [eqSum] at first
  have mid := first.trans (add_le_add_right (mul_le_mul_of_nonneg_left sharedBound (show (0:ℤ)≤21 by decide)) _)
  have coarse := high_surplus_global S B ground fit size cover
  have pal : 3 * Y ≤ c * ∑ D ∈ H, (degree B D - 5) := by
    unfold Y
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun D hd => (pbound D hd).2
  have YY : Y ≤ 4 * W0 := by
    change 56 * (∑ D ∈ H, (degree B D - 5)) ≤ 4 * 13062 at coarse
    rcases price with ⟨hc,hw⟩ | ⟨hc,hw⟩ <;> rw [hc] at pal <;> rw [hw] <;> omega
  change Y ≤ 4 * W0 ∧ Y*Y ≤ Y*W0+9*P
  refine ⟨YY,?_⟩
  rcases price with ⟨hc,hw⟩ | ⟨hc,hw⟩
  · have margin : 421521408000 * Y ≤ 421521408000 * 6220 + 46309725 * P := by
      unfold Q at mid
      rw [hc] at mid
      omega
    have product := mul_le_mul_of_nonneg_left margin Ynonneg
    have boundP := mul_le_mul_of_nonneg_right YY Pnonneg
    rw [hw] at boundP ⊢
    simp only [mul_add, ← mul_assoc] at product
    have eq1 : Y * 421521408000 * Y = 421521408000 * (Y*Y) := by ac_rfl
    have eq2 : Y * 421521408000 * 6220 = 421521408000 * (Y*6220) := by ac_rfl
    have eq3 : Y * 46309725 * P = 46309725 * (Y*P) := by ac_rfl
    rw [eq1,eq2,eq3] at product
    omega
  · have margin : 105380352000 * Y ≤ 105380352000 * 1555 + 46309725 * P := by
      unfold Q at mid
      rw [hc] at mid
      omega
    have product := mul_le_mul_of_nonneg_left margin Ynonneg
    have boundP := mul_le_mul_of_nonneg_right YY Pnonneg
    rw [hw] at boundP ⊢
    simp only [mul_add, ← mul_assoc] at product
    have eq1 : Y * 105380352000 * Y = 105380352000 * (Y*Y) := by ac_rfl
    have eq2 : Y * 105380352000 * 1555 = 105380352000 * (Y*1555) := by ac_rfl
    have eq3 : Y * 46309725 * P = 46309725 * (Y*P) := by ac_rfl
    rw [eq1,eq2,eq3] at product
    omega


/-- Rank-eight mixed sum: the price of noncontaining blocks is exactly the
    five-face degree excess over degree(D), counted across the 56 faces. -/
theorem eight_cross_incidence (B : Finset (Finset α)) (D : Finset α) (d : D.card = 8) :
    (∑ U ∈ D.powersetCard 5, (g B U + 5 - degree B D)) =
      ∑ C ∈ B, if D ⊆ C then 0 else ((D ∩ C).card.choose 5 : ℤ) := by
  have column (C : Finset α) :
      (∑ U ∈ D.powersetCard 5, if U ⊆ C then (1 : ℤ) else 0) =
      ((D ∩ C).card.choose 5 : ℤ) := by
    rw [← sum_filter]
    have cut : (D.powersetCard 5).filter (· ⊆ C) = (D ∩ C).powersetCard 5 := by
      ext U
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨fun x hx => mem_inter.mpr ⟨h.1.1 hx,h.2 hx⟩,h.1.2⟩,
        fun h => ⟨⟨Finset.Subset.trans h.1 inter_subset_left,h.2⟩,
          Finset.Subset.trans h.1 inter_subset_right⟩⟩
    rw [cut,sum_const,nsmul_eq_mul,card_powersetCard,mul_one]
  have eq : (∑ U ∈ D.powersetCard 5, (g B U + 5 - degree B D)) =
      (∑ U ∈ D.powersetCard 5, degree B U) - 56 * degree B D := by
    have term (U : Finset α) : g B U + 5 - degree B D = degree B U - degree B D := by
      unfold g
      omega
    simp only [term,sum_sub_distrib,sum_const,nsmul_eq_mul,card_powersetCard,d]
    rfl
  rw [eq]
  unfold degree mass
  simp only [id_eq]
  rw [sum_comm]
  simp only [column,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro C _
  by_cases h : D ⊆ C
  · simp [h,d]
    decide
  · simp [h]


def meet7Weight (H : Finset (Finset α)) (p : Finset α → ℤ) : ℤ :=
  ∑ D ∈ H, ∑ E ∈ H, if (D ∩ E).card = 7 then p D * p E else 0

theorem shared_le_meet7 (S : Finset α) (B : Finset (Finset α))
    (fit : B ⊆ S.powersetCard 9) (p : Finset α → ℤ)
    (pn : ∀ D ∈ high S B, 0 ≤ p D) :
    sharedWeight B (high S B) p ≤ meet7Weight (high S B) p := by
  unfold sharedWeight meet7Weight
  apply sum_le_sum
  intro D hd
  apply sum_le_sum
  intro E he
  have pnonneg := mul_nonneg (pn D hd) (pn E he)
  by_cases h : D ≠ E
  · rw [ite_eq_left h]
    by_cases hz : degree B (D ∪ E) = 0
    · rw [hz,zero_mul]
      split
      · exact pnonneg
      · decide
    · have np : 0 < degree B (D ∪ E) := by have hn := degree_nonneg (B := B) (D ∪ E); omega
      have pos : 0 < (B.filter ((D ∪ E) ⊆ ·)).card := by rw [degree_card] at np; omega
      obtain ⟨C,hC⟩ := card_pos.mp pos
      have hc := mem_filter.mp hC
      have d := (mem_powersetCard.mp (mem_filter.mp hd).1).2
      have e := (mem_powersetCard.mp (mem_filter.mp he).1).2
      have sev := shared_seven d e (mem_powersetCard.mp (fit hc.1)).2 h
        (Finset.Subset.trans subset_union_left hc.2) (Finset.Subset.trans subset_union_right hc.2)
      rw [ite_eq_left sev]
      have uniq := shared_unique fit d e h
      exact (mul_le_mul_of_nonneg_right uniq pnonneg).trans_eq (one_mul _)
  · rw [ite_eq_right h]
    split
    · exact pnonneg
    · decide


/-- The two price tables use hundredths. Degrees outside 13..17 do not
    appear in high S B. -/
def yHundredths (j : ℤ) : ℤ :=
  if j = 13 then 55 else if j = 14 then 133 else if j = 15 then 210 else
  if j = 16 then 245 else if j = 17 then 320 else 0

def zHundredths (j : ℤ) : ℤ :=
  if j = 14 then 20 else if j = 15 then 53 else
  if j = 16 then 69 else if j = 17 then 80 else 0

theorem y_bound (j : ℤ) (lo : 13 ≤ j) (hi : j ≤ 17) :
    0 ≤ yHundredths j ∧ 3 * yHundredths j ≤ 80 * (j - 5) := by
  have h : j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem z_bound (j : ℤ) (lo : 13 ≤ j) (hi : j ≤ 17) :
    0 ≤ zHundredths j ∧ 3 * zHundredths j ≤ 20 * (j - 5) := by
  have h : j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem y_overlap (S : Finset α) (B : Finset (Finset α))
    (ground : S.card = 25) (fit : B ⊆ S.powersetCard 9) (size : B.card = 2212)
    (cover : ∀ T ∈ S.powersetCard 6, ∃ C ∈ B, T ⊆ C) :
    let p := fun D => yHundredths (degree B D)
    let Y := ∑ D ∈ high S B, p D
    Y ≤ 24880 ∧ Y*Y ≤ Y*6220 + 9 * sharedWeight B (high S B) p := by
  dsimp only
  have h := scaled_price_overlap S B (fun D => yHundredths (degree B D)) 80 6220
    (Or.inl ⟨rfl,rfl⟩) ground fit size cover (fun D hd =>
      y_bound _ (mem_filter.mp hd).2 (degree8_cap ground fit (mem_filter.mp hd).1))
  exact h

theorem z_overlap (S : Finset α) (B : Finset (Finset α))
    (ground : S.card = 25) (fit : B ⊆ S.powersetCard 9) (size : B.card = 2212)
    (cover : ∀ T ∈ S.powersetCard 6, ∃ C ∈ B, T ⊆ C) :
    let p := fun D => zHundredths (degree B D)
    let Z := ∑ D ∈ high S B, p D
    Z ≤ 6220 ∧ Z*Z ≤ Z*1555 + 9 * meet7Weight (high S B) p := by
  let p (D : Finset α) := zHundredths (degree B D)
  have pb (D : Finset α) (hd : D ∈ high S B) :=
    z_bound _ (mem_filter.mp hd).2 (degree8_cap ground fit (mem_filter.mp hd).1)
  have h := scaled_price_overlap S B p 20 1555
    (Or.inr ⟨rfl,rfl⟩) ground fit size cover pb
  dsimp only at h
  have bound := shared_le_meet7 S B fit p (fun D hd => (pb D hd).1)
  let Z := ∑ D ∈ high S B, p D
  change Z ≤ 6220 ∧ Z*Z ≤ Z*1555 + 9 * meet7Weight (high S B) p
  change Z ≤ 4*1555 ∧ Z*Z ≤ Z*1555 + 9 * sharedWeight B (high S B) p at h
  exact ⟨h.1,h.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left bound (by decide : (0:ℤ) ≤ 9)) _)⟩


/-- A common-block pair and an arbitrary intersection-seven pair are not
    interchangeable. This check deliberately has no common block. -/
theorem meet_not_shared_control :
    let D : Finset ℕ := {0,1,2,3,4,5,6,7}
    let E : Finset ℕ := {0,1,2,3,4,5,6,8}
    let H : Finset (Finset ℕ) := {D,E}
    let B : Finset (Finset ℕ) := {({0,1,2,3,4,5,6,7,9} : Finset ℕ),{0,1,2,3,4,5,6,8,10}}
    sharedWeight B H (fun _ => 1) = 0 ∧ meet7Weight H (fun _ => 1) = 2 := by
  decide

set_option maxRecDepth 2048 in
/-- The two possible neighbors per T,C bound is attained. -/
theorem two_choices_control :
    let T : Finset ℕ := {0,1,2,3,4,5}
    let D : Finset ℕ := {0,1,2,3,4,5,6,7}
    let C : Finset ℕ := {0,1,2,3,4,5,6,8,9}
    ((C.powersetCard 8).filter (fun E => T ⊆ E ∧ (D ∩ E).card = 7)).card = 2 := by
  decide


/-- The degree-weighted overlap really is the ordinary shared-block indicator
    (there can never be two common blocks for distinct high eight-sets). -/
theorem sharedWeight_indicator (S : Finset α) (B : Finset (Finset α))
    (fit : B ⊆ S.powersetCard 9) (p : Finset α → ℤ) :
    sharedWeight B (high S B) p =
      ∑ D ∈ high S B, ∑ E ∈ high S B,
        if D ≠ E ∧ (B.filter ((D ∪ E) ⊆ ·)).Nonempty then p D * p E else 0 := by
  unfold sharedWeight
  apply sum_congr rfl
  intro D hd
  apply sum_congr rfl
  intro E he
  by_cases h : D ≠ E
  · rw [ite_eq_left h]
    have uniq := shared_unique fit (mem_powersetCard.mp (mem_filter.mp hd).1).2
      (mem_powersetCard.mp (mem_filter.mp he).1).2 h
    rw [degree_card] at uniq ⊢
    by_cases yes : (B.filter ((D ∪ E) ⊆ ·)).Nonempty
    · have pos := card_pos.mpr yes
      have one : (B.filter ((D ∪ E) ⊆ ·)).card = 1 := by omega
      rw [ite_eq_left ⟨h,yes⟩, one, Nat.cast_one, one_mul]
    · have eq : (B.filter ((D ∪ E) ⊆ ·)) = ∅ := not_nonempty_iff_eq_empty.mp yes
      rw [ite_eq_right (fun hh => yes hh.2), eq, card_empty, Nat.cast_zero, zero_mul]
  · simp [h]


def share (B : Finset (Finset α)) (D E : Finset α) : ℤ :=
  if D = E then 0 else degree B (D ∪ E)

theorem share_supported (S : Finset α) (B : Finset (Finset α))
    (fit : B ⊆ S.powersetCard 9) (D E : Finset α)
    (hd : D ∈ high S B) (he : E ∈ high S B) :
    share B D E = 0 ∨ (share B D E = 1 ∧ D ≠ E ∧ (D ∩ E).card = 7) := by
  unfold share
  by_cases de : D = E
  · simp [de]
  · rw [ite_eq_right de]
    by_cases hz : degree B (D ∪ E) = 0
    · exact Or.inl hz
    · have d := (mem_powersetCard.mp (mem_filter.mp hd).1).2
      have e := (mem_powersetCard.mp (mem_filter.mp he).1).2
      have n := degree_nonneg (B := B) (D ∪ E)
      have one := shared_unique fit d e de
      have eq : degree B (D ∪ E) = 1 := by omega
      have pos : 0 < (B.filter ((D ∪ E) ⊆ ·)).card := by rw [degree_card] at eq; omega
      obtain ⟨C,hC⟩ := card_pos.mp pos
      have hc := mem_filter.mp hC
      exact Or.inr ⟨eq,de,shared_seven d e (mem_powersetCard.mp (fit hc.1)).2 de
        (Finset.Subset.trans subset_union_left hc.2) (Finset.Subset.trans subset_union_right hc.2)⟩

theorem sharedWeight_rel (B H : Finset (Finset α)) (p : Finset α → ℤ) :
    sharedWeight B H p = ∑ D ∈ H, ∑ E ∈ H, share B D E * (p D * p E) := by
  unfold sharedWeight share
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro E _
  by_cases h : D = E <;> simp [h]

end Eight

end GlobalCounting










































/-! Rank-four, -five and -eight forms for mixtures of block sizes.
Integer forms, with exact normalizations checked against the matching recurrence.
All sums preserve independently indexed entries, diagonal and coincident images.
No enumeration of 25-subset powersets occurs in proof checking. -/
set_option autoImplicit false
namespace PositiveForms
open Finset JohnsonSquares
variable {α ι : Type*} [DecidableEq α] {S : Finset α}

def step (s : ℕ) (k : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((s - i : ℕ) : ℤ) * k i + (i : ℤ) * k (i - 1)

noncomputable def kernel (r : ℕ) (k : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => k i
  | d+1, i => step (r+d+1) (kernel r k d) i

noncomputable def eraseSum : ℕ → Finset α → (Finset α → ℤ) → ℤ
  | 0, A, f => f A
  | d+1, A, f => ∑ x ∈ A, eraseSum d (A.erase x) f

noncomputable def liftMass (d : ℕ) (A U : Finset α) : ℤ :=
  eraseSum d A (fun V => if V = U then 1 else 0)

theorem one (A T : Finset α) (ht : T ⊆ A) (k : ℕ → ℤ) :
    (∑ x ∈ A, k (T.erase x).card) = step A.card k T.card := by
  have h₁ : (∑ x ∈ A \ T, k (T.erase x).card) = ∑ _ ∈ A \ T, k T.card := by
    apply sum_congr rfl
    intro x hx
    rw [erase_eq_of_notMem (mem_sdiff.mp hx).2]
  have h₂ : (∑ x ∈ T, k (T.erase x).card) = ∑ _ ∈ T, k (T.card - 1) := by
    apply sum_congr rfl
    intro x hx
    rw [card_erase_of_mem hx]
  rw [← sum_sdiff ht, h₁, h₂, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_sdiff_of_subset ht]
  rfl

theorem evalKernel (r d : ℕ) (k : ℕ → ℤ) (A B : Finset α) (ha : A.card = r+d) :
    eraseSum d A (fun U => k (U ∩ B).card) = kernel r k d (A ∩ B).card := by
  induction d generalizing A with
  | zero => rfl
  | succ d ih =>
    have ha' : A.card = r+d+1 := ha
    rw [eraseSum, kernel, ← ha', ← one A (A ∩ B) inter_subset_left (kernel r k d)]
    apply sum_congr rfl
    intro x hx
    rw [← erase_inter, ih]
    rw [card_erase_of_mem hx, ha]
    omega

theorem evalMass (r d : ℕ) (A : Finset α) (fit : A ⊆ S) (size : A.card = r+d)
    (f : Finset α → ℤ) :
    (∑ U ∈ S.powersetCard r, liftMass d A U * f U) = eraseSum d A f := by
  induction d generalizing A with
  | zero =>
    have hA : A ∈ S.powersetCard r := mem_powersetCard.mpr ⟨fit, by simpa using size⟩
    rw [eraseSum, sum_eq_single_of_mem A hA]
    · simp [liftMass, eraseSum]
    · intro U hU hne
      simp [liftMass, eraseSum, Ne.symm hne]
  | succ d ih =>
    simp only [liftMass, eraseSum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    have f₁ := Finset.Subset.trans (erase_subset x A) fit
    have s₁ : (A.erase x).card = r+d := by rw [card_erase_of_mem hx, size]; omega
    exact ih (A := A.erase x) f₁ s₁

theorem evalMassCross (r d e : ℕ) (k : ℕ → ℤ) (A B : Finset α)
    (fa : A ⊆ S) (fb : B ⊆ S) (sa : A.card = r+d) (sb : B.card = r+e) :
    (∑ U ∈ S.powersetCard r, ∑ V ∈ S.powersetCard r,
      liftMass d A U * (liftMass e B V * k (U ∩ V).card)) =
      kernel r (kernel r k e) d (A ∩ B).card := by
  calc
    _ = ∑ U ∈ S.powersetCard r, liftMass d A U *
          eraseSum e B (fun V => k (V ∩ U).card) := by
      apply sum_congr rfl
      intro U hU
      rw [← mul_sum, ← evalMass r e B fb sb]
      congr 1
      apply sum_congr rfl
      intro V _
      rw [inter_comm U V]
    _ = ∑ U ∈ S.powersetCard r, liftMass d A U *
          kernel r k e (U ∩ B).card := by
      apply sum_congr rfl
      intro U hU
      rw [evalKernel r e k B U sb, inter_comm B U]
    _ = _ := by rw [evalMass r d A fa sa, evalKernel r d (kernel r k e) A B sa]

variable (I : Finset ι) (A : ι → Finset α) (d : ι → ℕ) (w : ι → ℤ)

noncomputable def liftedWeight (U : Finset α) : ℤ :=
  ∑ i ∈ I, w i * liftMass (d i) (A i) U

theorem indexedIdentity (r : ℕ) (k : ℕ → ℤ)
    (fit : ∀ i ∈ I, A i ⊆ S) (size : ∀ i ∈ I, (A i).card = r+d i) :
    (∑ U ∈ S.powersetCard r, liftedWeight I A d w U *
      JohnsonSquares.response (S.powersetCard r) k (liftedWeight I A d w) U) =
      ∑ i ∈ I, ∑ b ∈ I,
        kernel r (kernel r k (d b)) (d i) (A i ∩ A b).card * (w i * w b) := by
  unfold liftedWeight response
  simp only [sum_mul, mul_sum]
  let L := S.powersetCard r
  let F := fun (i b : ι) (U V : Finset α) =>
    w i * liftMass (d i) (A i) U * (k (U ∩ V).card * (w b * liftMass (d b) (A b) V))
  change (∑ U ∈ L, ∑ V ∈ L, ∑ b ∈ I, ∑ i ∈ I, F i b U V) = _
  calc
    _ = ∑ U ∈ L, ∑ V ∈ L, ∑ i ∈ I, ∑ b ∈ I, F i b U V := by
      apply sum_congr rfl
      intro U _
      apply sum_congr rfl
      intro V _
      rw [sum_comm]
    _ = ∑ U ∈ L, ∑ i ∈ I, ∑ V ∈ L, ∑ b ∈ I, F i b U V := by
      apply sum_congr rfl
      intro U _
      rw [sum_comm]
    _ = ∑ i ∈ I, ∑ U ∈ L, ∑ V ∈ L, ∑ b ∈ I, F i b U V := by rw [sum_comm]
    _ = ∑ i ∈ I, ∑ U ∈ L, ∑ b ∈ I, ∑ V ∈ L, F i b U V := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro U _
      rw [sum_comm]
    _ = ∑ i ∈ I, ∑ b ∈ I, ∑ U ∈ L, ∑ V ∈ L, F i b U V := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro b hb
      rw [← evalMassCross r (d i) (d b) k (A i) (A b) (fit i hi) (fit b hb) (size i hi) (size b hb)]
      simp only [sum_mul]
      apply sum_congr rfl
      intro U hU
      apply sum_congr rfl
      intro V hV
      dsimp [F]
      ac_rfl

theorem positive (t a : ℕ) (k : ℕ → ℤ) (ground : S.card = t+t+1+a)
    (bal : Balanced t a k) (diag : 0 < k (t+1))
    (fit : ∀ i ∈ I, A i ⊆ S) (size : ∀ i ∈ I, (A i).card = (t+1)+d i) :
    0 ≤ ∑ i ∈ I, ∑ b ∈ I,
      kernel (t+1) (kernel (t+1) k (d b)) (d i) (A i ∩ A b).card * (w i * w b) := by
  rw [← indexedIdentity I A d w (t+1) k fit size]
  exact JohnsonSquares.nonnegative ground bal diag _

theorem paired (t a : ℕ) (k : ℕ → ℤ) (ground : S.card = t+t+1+a)
    (bal : Balanced t a k)
    (fit : ∀ i ∈ I, A i ⊆ S) (size : ∀ i ∈ I, (A i).card = (t+1)+d i) :
    let L := S.powersetCard (t+1)
    let H := liftedWeight I A d w
    (((a : ℤ) + (t+1 : ℕ)) * k (t+1)) *
      (∑ i ∈ I, ∑ b ∈ I,
      kernel (t+1) (kernel (t+1) k (d b)) (d i) (A i ∩ A b).card * (w i * w b))
      = (a : ℤ) * ∑ U ∈ L, response L k H U * response L k H U := by
  dsimp only
  rw [← indexedIdentity I A d w (t+1) k fit size]
  exact JohnsonSquares.pairing ground bal _ _

/-- Rank normalizations (25 ambient labels). -/
def base4 : ℕ → ℤ
  | 0 => 2
  | 1 => -9
  | 2 => 57
  | 3 => -570
  | 4 => 11970
  | _ => 0

def base5 : ℕ → ℤ := JohnsonSquares.coeff25

def base8 : ℕ → ℤ
  | 0 => 28
  | 1 => -35
  | 2 => 55
  | 3 => -110
  | 4 => 286
  | 5 => -1001
  | 6 => 5005
  | 7 => -40040
  | 8 => 680680
  | _ => 0

theorem bal4 : Balanced 3 18 base4 := by
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem bal5 : Balanced 4 16 base5 := JohnsonSquares.balanced25

theorem bal8 : Balanced 7 10 base8 := by
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Factorials of possible deletion lengths are removed by scaling each endpoint. -/
def adjust4 (d : ℕ) : ℤ := if d = 2 then 1 else 2
def adjust5 (d : ℕ) : ℤ := if d = 3 then 1 else 6
def adjust8 (_d : ℕ) : ℤ := 1

noncomputable def mixed (r : ℕ) (k : ℕ → ℤ) (adj : ℕ → ℤ) (s t i : ℕ) : ℤ :=
  kernel r (kernel r k (t-r)) (s-r) i * (adj (s-r) * adj (t-r))

/-- Integer numerator scales: 47880, 2790720, 680680. -/
noncomputable def k4 : ℕ → ℕ → ℕ → ℤ := mixed 4 base4 adjust4
noncomputable def k5 : ℕ → ℕ → ℕ → ℤ := mixed 5 base5 adjust5
noncomputable def k8 : ℕ → ℕ → ℕ → ℤ := mixed 8 base8 adjust8

theorem positiveMixed (t a : ℕ) (k : ℕ → ℤ) (adj : ℕ → ℤ)
    (ground : S.card = t+t+1+a) (bal : Balanced t a k) (diag : 0 < k (t+1))
    (fit : ∀ i ∈ I, A i ⊆ S) (size : ∀ i ∈ I, t+1 ≤ (A i).card) :
    0 ≤ ∑ i ∈ I, ∑ b ∈ I,
      mixed (t+1) k adj (A i).card (A b).card (A i ∩ A b).card * (w i * w b) := by
  let d' := fun i => (A i).card - (t+1)
  let w' := fun i => adj (d' i) * w i
  have sz : ∀ i ∈ I, (A i).card = (t+1)+d' i := by
    intro i hi
    dsimp [d']
    have h := size i hi
    omega
  have h := positive I A d' w' t a k ground bal diag fit sz
  refine le_trans h ?_
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro b hb
  unfold mixed
  dsimp [d', w']
  ac_rfl

theorem positive4 (ground : S.card = 25) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, 4 ≤ (A i).card) :
    0 ≤ ∑ i ∈ I, ∑ b ∈ I, k4 (A i).card (A b).card (A i ∩ A b).card * (w i * w b) :=
  positiveMixed I A w 3 18 base4 adjust4 ground bal4 (by decide) fit size

theorem positive5 (ground : S.card = 25) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, 5 ≤ (A i).card) :
    0 ≤ ∑ i ∈ I, ∑ b ∈ I, k5 (A i).card (A b).card (A i ∩ A b).card * (w i * w b) :=
  positiveMixed I A w 4 16 base5 adjust5 ground bal5 (by decide) fit size

theorem positive8 (ground : S.card = 25) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, 8 ≤ (A i).card) :
    0 ≤ ∑ i ∈ I, ∑ b ∈ I, k8 (A i).card (A b).card (A i ∩ A b).card * (w i * w b) :=
  positiveMixed I A w 7 10 base8 adjust8 ground bal8 (by decide) fit size

/-- Unnormalized signed matching recurrence; denominator is independent of sizes. -/
noncomputable def numerator : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 1
  | j+1, n, k, l, i =>
    (i : ℤ) * ((n : ℤ) - (k : ℤ) - (l : ℤ) + i) *
      numerator j (n-2) (k-1) (l-1) (i-1) -
    ((k-i : ℕ) : ℤ) * ((l-i : ℕ) : ℤ) *
      numerator j (n-2) (k-1) (l-1) i

noncomputable def denominator : ℕ → ℕ → ℤ
  | 0, _ => 1
  | j+1, n => ((j+1 : ℕ) : ℤ) * ((n-(j+1) : ℕ) : ℤ) * denominator j (n-2)

/- Matching recurrence checks on every physically possible entry in the application.
Rows include both directions, and the boundary at the full intersection. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem normalization4 :
    ∀ k l i : Fin 7, (k.val = 5 ∨ k.val = 6) → (l.val = 5 ∨ l.val = 6) →
      i.val ≤ k.val → i.val ≤ l.val →
      denominator 4 25 * k4 k l i = 47880 * numerator 4 25 k l i := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem normalization5 :
    ∀ k l i : Fin 9, (k.val = 5 ∨ k.val = 6 ∨ k.val = 8) →
      (l.val = 5 ∨ l.val = 6 ∨ l.val = 8) →
      i.val ≤ k.val → i.val ≤ l.val →
      denominator 5 25 * k5 k l i = 2790720 * numerator 5 25 k l i := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem normalization8 :
    ∀ k l i : Fin 10, (k.val = 8 ∨ k.val = 9) → (l.val = 8 ∨ l.val = 9) →
      i.val ≤ k.val → i.val ≤ l.val →
      denominator 8 25 * k8 k l i = 680680 * numerator 8 25 k l i := by decide

/-- Cross term on independently indexed ordered entries. -/
def cross (K : ℕ → ℕ → ℕ → ℤ) (u v : ι → ℤ) : ℤ :=
  ∑ i ∈ I, ∑ b ∈ I, K (A i).card (A b).card (A i ∩ A b).card * (u i * v b)

/-- Algebra for centered squares, with no symmetry or sign hypotheses on weights. -/
theorem centeredAlgebra (K : ℕ → ℕ → ℕ → ℤ) (u v : ι → ℤ) :
    cross I A K (fun i => u i - v i) (fun i => u i - v i) =
      cross I A K u u - cross I A K u v -
      (cross I A K v u - cross I A K v v) := by
  unfold cross
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  omega

theorem centered4 (ground : S.card = 25) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, 4 ≤ (A i).card) (u v : ι → ℤ) :
    cross I A k4 u v + cross I A k4 v u - cross I A k4 v v ≤ cross I A k4 u u := by
  have h := positive4 I A (fun i => u i - v i) ground fit size
  change 0 ≤ cross I A k4 (fun i => u i - v i) (fun i => u i - v i) at h
  rw [centeredAlgebra] at h
  omega

theorem centered5 (ground : S.card = 25) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, 5 ≤ (A i).card) (u v : ι → ℤ) :
    cross I A k5 u v + cross I A k5 v u - cross I A k5 v v ≤ cross I A k5 u u := by
  have h := positive5 I A (fun i => u i - v i) ground fit size
  change 0 ≤ cross I A k5 (fun i => u i - v i) (fun i => u i - v i) at h
  rw [centeredAlgebra] at h
  omega

theorem centered8 (ground : S.card = 25) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, 8 ≤ (A i).card) (u v : ι → ℤ) :
    cross I A k8 u v + cross I A k8 v u - cross I A k8 v v ≤ cross I A k8 u u := by
  have h := positive8 I A (fun i => u i - v i) ground fit size
  change 0 ≤ cross I A k8 (fun i => u i - v i) (fun i => u i - v i) at h
  rw [centeredAlgebra] at h
  omega

/-- Clearing a common weight denominator in a centered inequality. -/
theorem cross_scale (K : ℕ → ℕ → ℕ → ℤ) (u v : ι → ℤ) (D E : ℤ) :
    cross I A K (fun i => D*u i) (fun i => E*v i) = D*E*cross I A K u v := by
  unfold cross
  simp only [mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro b hb
  ac_rfl

theorem centeredScaled (K : ℕ → ℕ → ℕ → ℤ)
    (pos : ∀ w : ι → ℤ, 0 ≤ cross I A K w w)
    (u v : ι → ℤ) (D : ℤ) :
    D * (cross I A K u v + cross I A K v u) - cross I A K v v ≤
      D * D * cross I A K u u := by
  have h := pos (fun i => D*u i - v i)
  rw [centeredAlgebra, cross_scale I A K u u D D] at h
  have a := cross_scale I A K u v D 1
  have b := cross_scale I A K v u 1 D
  simp only [one_mul, mul_one] at a b
  rw [a, b] at h
  rw [mul_add]
  omega

theorem centeredScaled4 (ground : S.card = 25) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, 4 ≤ (A i).card) (u v : ι → ℤ) (D : ℤ) :
    D * (cross I A k4 u v + cross I A k4 v u) - cross I A k4 v v ≤
      D * D * cross I A k4 u u :=
  centeredScaled I A k4 (fun w => positive4 I A w ground fit size) u v D

theorem centeredScaled5 (ground : S.card = 25) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, 5 ≤ (A i).card) (u v : ι → ℤ) (D : ℤ) :
    D * (cross I A k5 u v + cross I A k5 v u) - cross I A k5 v v ≤
      D * D * cross I A k5 u u :=
  centeredScaled I A k5 (fun w => positive5 I A w ground fit size) u v D

theorem centeredScaled8 (ground : S.card = 25) (fit : ∀ i ∈ I, A i ⊆ S)
    (size : ∀ i ∈ I, 8 ≤ (A i).card) (u v : ι → ℤ) (D : ℤ) :
    D * (cross I A k8 u v + cross I A k8 v u) - cross I A k8 v v ≤
      D * D * cross I A k8 u u :=
  centeredScaled I A k8 (fun w => positive8 I A w ground fit size) u v D

end PositiveForms
namespace DoubleCenters
open Finset PositiveForms
variable {α : Type*} [DecidableEq α] {S : Finset α}

/-- Ten positive bands and a zero band below 31. -/
def band (g : ℤ) : Fin 11 :=
  if g < 31 then 0 else if g < 34 then 1 else if g < 37 then 2 else
  if g < 39 then 3 else if g < 42 then 4 else if g < 46 then 5 else
  if g < 53 then 6 else if g < 70 then 7 else if g < 100 then 8 else
  if g < 180 then 9 else 10

def c (x : Fin 11) : ℤ :=
  match x.val with
  | 1 => 254
  | 2 => 260
  | 3 => 262
  | 4 => 266
  | 5 => 270
  | 6 => 280
  | 7 => 292
  | 8 => 302
  | 9 => 320
  | 10 => 360
  | _ => 0

def rate (x : Fin 11) : ℤ :=
  match x.val with
  | 1 => 40
  | 2 => 66
  | 3 => 74
  | 4 => 90
  | 5 => 104
  | 6 => 130
  | 7 => 165
  | 8 => 190
  | 9 => 220
  | 10 => 260
  | _ => 0

def y (j : ℤ) : ℤ :=
  if j = 13 then 55 else if j = 14 then 133 else if j = 15 then 210 else
  if j = 16 then 245 else if j = 17 then 320 else 0

def z (j : ℤ) : ℤ :=
  if j = 14 then 20 else if j = 15 then 53 else
  if j = 16 then 69 else if j = 17 then 80 else 0

/-- The scales of k4 and k5 are 47880 and 2790720. Each c is in thousandths.
    The common integral scale for K is 707179477971960000000. -/
noncomputable def K (x x' : Fin 11) (i : ℕ) : ℤ :=
  1916252370560 * c x * c x' * k4 5 5 i + 3203136015625000 * k5 5 5 i

noncomputable def Q (x : Fin 11) (i : ℕ) : ℤ := max 0 (K x x i)

/-- 2441880000 times z_c. -/
noncomputable def Z (x : Fin 11) (i : ℕ) : ℤ :=
  51 * c x * k4 5 6 i + 875 * k5 5 6 i

def drop (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((6-i : ℕ) : ℤ)*f i + (i : ℤ)*f (i-1)

/-- t scale 28287179118878400000000000. -/
noncomputable def t (x : Fin 11) (i : ℕ) : ℤ :=
  23168361360000000 * Z x i - rate x * drop (Q x) i

noncomputable def v (x : Fin 11) : ℤ :=
  min (t x 0) (min (t x 1) (min (t x 2) (min (t x 3) (min (t x 4) (t x 5)))))

noncomputable def Acredit (g : ℤ) : ℤ :=
  rate (band g) * g * (4*g*(t (band g) 5 - v (band g)) + 8708*v (band g))

/-- Acredit denominator 282871791188784000000000000000. -/
def creditScale : ℤ := 282871791188784000000000000000

def V4 (g : ℤ) : ℤ := 34587520*c (band g)*rate (band g)*g
def V5 (g j : ℤ) : ℤ := 2348125*(rate (band g)*g + 100*z j)
def V8 (j : ℤ) : ℤ := y j
def D4 : ℤ := 2665890000000
def D5 : ℤ := 1857630000
def D8 : ℤ := 100

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem mixedCheck : ∀ x x' : Fin 11, ∀ i : Fin 6,
    2*rate x*rate x'*K x x' i ≤ rate x*rate x*Q x i + rate x'*rate x'*Q x' i := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem rateNonneg : ∀ x : Fin 11, 0 ≤ rate x := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem tCheck : ∀ x : Fin 11, ∀ i : Fin 6,
    v x + (if i = 5 then t x 5-v x else 0) ≤ t x i := by decide

theorem tBound (x : Fin 11) (i : ℕ) (hi : i ≤ 5) :
    v x + (if i = 5 then t x 5-v x else 0) ≤ t x i := by
  have h := tCheck x ⟨i, by omega⟩
  simpa [Fin.ext_iff] using h

theorem mixedBound (x x' : Fin 11) (i : ℕ) (hi : i ≤ 5) :
    2*rate x*rate x'*K x x' i ≤ rate x*rate x*Q x i + rate x'*rate x'*Q x' i :=
  mixedCheck x x' ⟨i, by omega⟩

def five (S : Finset α) := S.powersetCard 5
def six (S : Finset α) := S.powersetCard 6
def hu (g : ℤ) := rate (band g)*g

theorem huNonneg (g : ℤ) (hg : 0 ≤ g) : 0 ≤ hu g :=
  mul_nonneg (rateNonneg _) hg

/-- Class-pair quadratic bound counts both orders, including U=V. -/
theorem oldQuadratic (g : Finset α → ℤ) (gn : ∀ U ∈ five S, 0 ≤ g U) :
    (∑ U ∈ five S, ∑ V ∈ five S,
      hu (g U)*hu (g V)*K (band (g U)) (band (g V)) (U ∩ V).card) ≤
    ∑ U ∈ five S, ∑ V ∈ five S,
      rate (band (g U))*rate (band (g U))*Q (band (g U)) (U ∩ V).card*(g U*g V) := by
  let L := five S
  let P := fun U V : Finset α =>
    hu (g U)*hu (g V)*K (band (g U)) (band (g V)) (U ∩ V).card
  let R := fun U V : Finset α =>
    rate (band (g U))*rate (band (g U))*Q (band (g U)) (U ∩ V).card*(g U*g V)
  change (∑ U ∈ L, ∑ V ∈ L, P U V) ≤ ∑ U ∈ L, ∑ V ∈ L, R U V
  have hpoint : ∀ U ∈ L, ∀ V ∈ L, 2*P U V ≤ R U V + R V U := by
    intro U hU V hV
    have hc : (U ∩ V).card ≤ 5 := (card_le_card inter_subset_left).trans
      (mem_powersetCard.mp hU).2.le
    have h := mul_le_mul_of_nonneg_right (mixedBound (band (g U)) (band (g V)) _ hc)
      (mul_nonneg (gn U hU) (gn V hV))
    unfold P R hu
    rw [inter_comm V U]
    rw [add_mul] at h
    calc
      _ = 2*rate (band (g U))*rate (band (g V))*K (band (g U)) (band (g V)) (U ∩ V).card*(g U*g V) := by ac_rfl
      _ ≤ _ := h.trans_eq (by congr 1; ac_rfl)
  have hsum := sum_le_sum (fun U hU => sum_le_sum (fun V hV => hpoint U hU V hV))
  simp only [← mul_sum, sum_add_distrib] at hsum
  have hs : (∑ U ∈ L, ∑ V ∈ L, R V U) = ∑ U ∈ L, ∑ V ∈ L, R U V := sum_comm
  rw [hs] at hsum
  omega


noncomputable def quad (g : Finset α → ℤ) (S : Finset α) : ℤ :=
  ∑ U ∈ five S, ∑ V ∈ five S,
    hu (g U)*hu (g V)*K (band (g U)) (band (g V)) (U ∩ V).card

noncomputable def linear (g w : Finset α → ℤ) (S : Finset α) : ℤ :=
  ∑ U ∈ five S, hu (g U) * (∑ T ∈ six S, (23168361360000000 * Z (band (g U)) (U ∩ T).card) * w T)

noncomputable def costOld (g w : Finset α → ℤ) (S : Finset α) : ℤ :=
  linear g w S - 4 * quad g S

/-- The bound after using the mixed class comparison and the deletion identity.
    No positivity assumption on individual kernels. -/
theorem oldChargeBound (g w : Finset α → ℤ) (gn : ∀ U ∈ five S, 0 ≤ g U)
    (del : ∀ U ∈ five S,
      (∑ V ∈ five S, Q (band (g U)) (U ∩ V).card * (4*g V)) =
        ∑ T ∈ six S, drop (Q (band (g U))) (U ∩ T).card * w T) :
    (∑ U ∈ five S, hu (g U) * ∑ T ∈ six S, t (band (g U)) (U ∩ T).card * w T)
      ≤ costOld g w S := by
  have hquad := oldQuadratic g gn
  change quad g S ≤ _ at hquad
  have h4 := mul_le_mul_of_nonneg_left hquad (show (0:ℤ) ≤ 4 by decide)
  have eqQuad :
      4 * (∑ U ∈ five S, ∑ V ∈ five S,
        rate (band (g U))*rate (band (g U))*Q (band (g U)) (U ∩ V).card*(g U*g V)) =
      ∑ U ∈ five S, hu (g U) * (rate (band (g U)) *
        ∑ T ∈ six S, drop (Q (band (g U))) (U ∩ T).card * w T) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro U hU
    rw [← del U hU]
    simp only [mul_sum]
    apply sum_congr rfl
    intro V hV
    unfold hu
    ac_rfl
  rw [eqQuad] at h4
  have hlin :
      (∑ U ∈ five S, hu (g U) * ∑ T ∈ six S, t (band (g U)) (U ∩ T).card * w T) =
      linear g w S -
        ∑ U ∈ five S, hu (g U) * (rate (band (g U)) *
          ∑ T ∈ six S, drop (Q (band (g U))) (U ∩ T).card * w T) := by
    unfold t linear
    simp only [mul_sum, sub_mul, sum_sub_distrib, mul_sub, mul_assoc]
  unfold costOld
  omega

/-- The incidence sum for five-faces identifies exactly those intersections of size five. -/
theorem fullInter {U T : Finset α} (h : U.card = 5) :
    (U ∩ T).card = 5 ↔ U ⊆ T := by
  constructor
  · intro hi
    have hh : U ∩ T = U := eq_of_subset_of_card_le inter_subset_left (by omega)
    intro x hx
    exact (mem_inter.mp (hh.symm ▸ hx)).2
  · intro sub
    rw [inter_eq_left.mpr sub, h]

/-- The per-U comparison uses precisely E=8708 and the physical deletion link. -/
theorem tSum (g w : Finset α → ℤ) (U : Finset α) (hU : U ∈ five S)
    (wn : ∀ T ∈ six S, 0 ≤ w T)
    (total : ∑ T ∈ six S, w T = 8708)
    (link : ∑ T ∈ (six S).filter (U ⊆ ·), w T = 4*g U) :
    4*g U*(t (band (g U)) 5 - v (band (g U))) + 8708*v (band (g U)) ≤
      ∑ T ∈ six S, t (band (g U)) (U ∩ T).card * w T := by
  let x := band (g U)
  let W := six S
  let delta := t x 5 - v x
  have hc : U.card = 5 := (mem_powersetCard.mp hU).2
  have hp : ∀ T ∈ W, (v x + (if U ⊆ T then delta else 0))*w T ≤ t x (U ∩ T).card*w T := by
    intro T hT
    have hi : (U ∩ T).card ≤ 5 := (card_le_card inter_subset_left).trans hc.le
    have h := tBound x _ hi
    have h' : v x + (if U ⊆ T then delta else 0) ≤ t x (U ∩ T).card := by
      simpa only [fullInter hc] using h
    exact mul_le_mul_of_nonneg_right h' (wn T hT)
  have hh := sum_le_sum hp
  simp only [add_mul, sum_add_distrib, ← mul_sum, ite_mul, zero_mul] at hh
  rw [← sum_filter, ← mul_sum] at hh
  change v x * (∑ T ∈ six S, w T) + delta * (∑ T ∈ (six S).filter (U ⊆ ·), w T) ≤ _ at hh
  rw [link, total] at hh
  calc
    _ = v x * 8708 + delta * (4*g U) := by unfold x delta; ac_rfl
    _ ≤ _ := hh

theorem oldCredit (g w : Finset α → ℤ) (gn : ∀ U ∈ five S, 0 ≤ g U)
    (wn : ∀ T ∈ six S, 0 ≤ w T) (total : ∑ T ∈ six S, w T = 8708)
    (link : ∀ U ∈ five S, ∑ T ∈ (six S).filter (U ⊆ ·), w T = 4*g U)
    (del : ∀ U ∈ five S,
      (∑ V ∈ five S, Q (band (g U)) (U ∩ V).card * (4*g V)) =
        ∑ T ∈ six S, drop (Q (band (g U))) (U ∩ T).card * w T) :
    (∑ U ∈ five S, Acredit (g U)) ≤ costOld g w S := by
  refine le_trans (sum_le_sum ?_) (oldChargeBound g w gn del)
  intro U hU
  exact mul_le_mul_of_nonneg_left (tSum g w U hU wn total (link U hU)) (huNonneg _ (gn U hU))

def lowerSlope (x : Fin 11) : ℤ :=
  match x.val with
  | 1 => 49999
  | 2 => 82378
  | 3 => 92328
  | 4 => 112167
  | 5 => 129555
  | 6 => 162323
  | 7 => 205529
  | 8 => 236295
  | 9 => 274229
  | 10 => 327190
  | _ => 0

def lowerIntercept (x : Fin 11) : ℤ :=
  match x.val with
  | 1 => -1523286
  | 2 => -2640570
  | 3 => -3008012
  | 4 => -3776125
  | 5 => -4496882
  | 6 => -6018661
  | 7 => -8285878
  | 8 => -10320667
  | 9 => -13261495
  | 10 => -19031881
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem envelopeCheck : ∀ x : Fin 11,
    creditScale * lowerSlope x ≤ 1000000*(4*rate x*(t x 5-v x)) ∧
    creditScale * lowerIntercept x ≤ 1000000*(8708*rate x*v x) := by decide

theorem lowerEnvelope (g : ℤ) (hg : 0≤g) :
    creditScale * (g*(lowerSlope (band g)*g+lowerIntercept (band g))) ≤ 1000000*Acredit g := by
  let x := band g
  have h := envelopeCheck x
  have h1 := mul_le_mul_of_nonneg_right h.1 hg
  have h2 := add_le_add h1 h.2
  have h3 := mul_le_mul_of_nonneg_right h2 hg
  calc
    _ = (creditScale*lowerSlope x*g+creditScale*lowerIntercept x)*g := by
      dsimp [x]
      simp only [mul_add, add_mul]
      congr 1 <;> ac_rfl
    _ ≤ _ := h3
    _ = _ := by
      unfold Acredit
      dsimp [x]
      simp only [mul_add, add_mul]
      congr 1 <;> ac_rfl

end DoubleCenters

namespace DoubleForms
open Finset PositiveForms DoubleCenters
variable {α : Type*} [DecidableEq α] {S : Finset α}

/-- Bilinear form on two independent levels or selected indexed subfamilies. -/
def pair (K : ℕ → ℕ → ℕ → ℤ) (L M : Finset (Finset α))
    (u v : Finset α → ℤ) : ℤ :=
  ∑ U ∈ L, ∑ V ∈ M, K U.card V.card (U ∩ V).card * (u U*v V)

theorem pair_scale (K : ℕ → ℕ → ℕ → ℤ) (L M : Finset (Finset α))
    (u v : Finset α → ℤ) (D E : ℤ) :
    pair K L M (fun U => D*u U) (fun U => E*v U) = D*E*pair K L M u v := by
  unfold pair
  simp only [mul_sum]
  apply sum_congr rfl
  intro U hU
  apply sum_congr rfl
  intro V hV
  ac_rfl

theorem pair_left (K : ℕ → ℕ → ℕ → ℤ) (L M N : Finset (Finset α))
    (h : Disjoint L M) (u v : Finset α → ℤ) :
    pair K (L ∪ M) N u v = pair K L N u v + pair K M N u v := by
  unfold pair
  rw [sum_union h]

theorem pair_right (K : ℕ → ℕ → ℕ → ℤ) (L M N : Finset (Finset α))
    (h : Disjoint M N) (u v : Finset α → ℤ) :
    pair K L (M ∪ N) u v = pair K L M u v + pair K L N u v := by
  unfold pair
  simp only [sum_union h, sum_add_distrib]

theorem pair_change (K : ℕ → ℕ → ℕ → ℤ) (L M : Finset (Finset α)) {u v u' v' : Finset α → ℤ}
    (hu : ∀ U ∈ L, u U = u' U) (hv : ∀ V ∈ M, v V = v' V) :
    pair K L M u v = pair K L M u' v' := by
  unfold pair
  apply sum_congr rfl
  intro U hU
  apply sum_congr rfl
  intro V hV
  rw [hu U hU, hv V hV]

theorem pair_symm (K : ℕ → ℕ → ℕ → ℤ) (L M : Finset (Finset α)) (u v : Finset α → ℤ)
    (symm : ∀ U ∈ L, ∀ V ∈ M, K U.card V.card (U ∩ V).card = K V.card U.card (U ∩ V).card) :
    pair K L M u v = pair K M L v u := by
  unfold pair
  rw [sum_comm]
  apply sum_congr rfl
  intro V hV
  apply sum_congr rfl
  intro U hU
  rw [symm U hU V hV, inter_comm U V, mul_comm (u U) (v V)]

theorem centerFamily (K : ℕ → ℕ → ℕ → ℤ) (L M : Finset (Finset α)) (u v : Finset α → ℤ)
    (D : ℤ) (h : Disjoint L M)
    (pos : ∀ w : Finset α → ℤ, 0 ≤ pair K (L ∪ M) (L ∪ M) w w) :
    D*(pair K L M u v + pair K M L v u) - pair K M M v v ≤ D*D*pair K L L u u := by
  let a := fun U => if U ∈ L then D*u U else -v U
  have haL : ∀ U ∈ L, a U = D*u U := fun U hU => ite_eq_left hU
  have haM : ∀ U ∈ M, a U = -v U := fun U hU => ite_eq_right (fun hL => disjoint_left.mp h hL hU)
  have H := pos a
  rw [pair_left K L M _ h, pair_right K L L M h, pair_right K M L M h] at H
  rw [pair_change K L L haL haL, pair_change K L M haL haM,
      pair_change K M L haM haL, pair_change K M M haM haM] at H
  have h₁ : (fun U => -v U) = (fun U => (-1:ℤ)*v U) := by funext U; simp
  rw [h₁, pair_scale, pair_scale, pair_scale, pair_scale] at H
  simp only [mul_neg, neg_mul, one_mul, mul_one, neg_neg] at H
  rw [mul_add]
  omega

omit [DecidableEq α] in
theorem levelDisjoint (S : Finset α) (a b : ℕ) (h : a ≠ b) :
    Disjoint (S.powersetCard a) (S.powersetCard b) := by
  rw [disjoint_left]
  intro U hU hV
  exact h ((mem_powersetCard.mp hU).2.symm.trans (mem_powersetCard.mp hV).2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem symm4Check : ∀ k l i : Fin 7, (k.val = 5 ∨ k.val = 6) → (l.val = 5 ∨ l.val = 6) →
      i.val ≤ k.val → i.val ≤ l.val → k4 k l i = k4 l k i := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem symm5Check : ∀ k l i : Fin 9, (k.val = 5 ∨ k.val = 6 ∨ k.val = 8) →
      (l.val = 5 ∨ l.val = 6 ∨ l.val = 8) →
      i.val ≤ k.val → i.val ≤ l.val → k5 k l i = k5 l k i := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem symm8Check : ∀ k l i : Fin 10, (k.val = 8 ∨ k.val = 9) → (l.val = 8 ∨ l.val = 9) →
      i.val ≤ k.val → i.val ≤ l.val → k8 k l i = k8 l k i := by decide

theorem symm4 (k l i : ℕ) (hk : k=5 ∨ k=6) (hl : l=5 ∨ l=6) (hi : i≤k) (hj : i≤l) :
    k4 k l i = k4 l k i := symm4Check ⟨k, by omega⟩ ⟨l, by omega⟩ ⟨i, by omega⟩ hk hl hi hj

theorem symm5 (k l i : ℕ) (hk : k=5 ∨ k=6 ∨ k=8) (hl : l=5 ∨ l=6 ∨ l=8) (hi : i≤k) (hj : i≤l) :
    k5 k l i = k5 l k i := symm5Check ⟨k, by omega⟩ ⟨l, by omega⟩ ⟨i, by omega⟩ hk hl hi hj

theorem symm8 (k l i : ℕ) (hk : k=8 ∨ k=9) (hl : l=8 ∨ l=9) (hi : i≤k) (hj : i≤l) :
    k8 k l i = k8 l k i := symm8Check ⟨k, by omega⟩ ⟨l, by omega⟩ ⟨i, by omega⟩ hk hl hi hj


def old4w (g : Finset α → ℤ) (U : Finset α) := V4 (g U)
def old5w (g : Finset α → ℤ) (U : Finset α) := V5 (g U) 0
def new5w (j : Finset α → ℤ) (D : Finset α) := V5 0 (j D)
def new8w (j : Finset α → ℤ) (D : Finset α) := V8 (j D)

def multiplier4 : ℤ := 36809023715217
def multiplier5 : ℤ := 13349758093144704000
def multiplier8 : ℤ := 7659608681024272413840168000000000000
def factor : ℤ := 5744873219548320
def grandScale : ℤ := 1625062577766109635320330042880000000000000000

noncomputable def gainOld4 (S : Finset α) (g w : Finset α → ℤ) : ℤ :=
  D4*(pair k4 (six S) (five S) w (old4w g) + pair k4 (five S) (six S) (old4w g) w)
    - pair k4 (five S) (five S) (old4w g) (old4w g)

noncomputable def gainOld5 (S : Finset α) (g w : Finset α → ℤ) : ℤ :=
  D5*(pair k5 (six S) (five S) w (old5w g) + pair k5 (five S) (six S) (old5w g) w)
    - pair k5 (five S) (five S) (old5w g) (old5w g)

noncomputable def gainNew5 (S E : Finset (Finset α)) (w j : Finset α → ℤ) : ℤ :=
  D5*(pair k5 S E w (new5w j) + pair k5 E S (new5w j) w) -
    pair k5 E E (new5w j) (new5w j)

noncomputable def gainNew8 (B E : Finset (Finset α)) (j : Finset α → ℤ) : ℤ :=
  D8*(pair k8 B E (fun _ => 1) (new8w j) + pair k8 E B (new8w j) (fun _ => 1)) -
    pair k8 E E (new8w j) (new8w j)

noncomputable def mixDebit (S : Finset α) (E : Finset (Finset α)) (g j : Finset α → ℤ) : ℤ :=
  pair k5 (five S) E (old5w g) (new5w j) + pair k5 E (five S) (new5w j) (old5w g)

theorem oldSymm4 (S : Finset α) (g w : Finset α → ℤ) :
    pair k4 (six S) (five S) w (old4w g) = pair k4 (five S) (six S) (old4w g) w :=
  pair_symm _ _ _ _ _ (fun _U hU _V hV =>
    symm4 _ _ _ (Or.inr (mem_powersetCard.mp hU).2) (Or.inl (mem_powersetCard.mp hV).2)
      (card_le_card inter_subset_left) (card_le_card inter_subset_right))

theorem oldSymm5 (S : Finset α) (g w : Finset α → ℤ) :
    pair k5 (six S) (five S) w (old5w g) = pair k5 (five S) (six S) (old5w g) w :=
  pair_symm _ _ _ _ _ (fun _U hU _V hV =>
    symm5 _ _ _ (Or.inr (Or.inl (mem_powersetCard.mp hU).2)) (Or.inl (mem_powersetCard.mp hV).2)
      (card_le_card inter_subset_left) (card_le_card inter_subset_right))

theorem formOldLin (S : Finset α) (g w : Finset α → ℤ) :
    multiplier4*(D4*(pair k4 (five S) (six S) (old4w g) w + pair k4 (five S) (six S) (old4w g) w)) +
    multiplier5*(D5*(pair k5 (five S) (six S) (old5w g) w + pair k5 (five S) (six S) (old5w g) w)) =
    factor * linear g w S := by
  have c4 : multiplier4*D4*2*34587520 = factor*23168361360000000*51 := by decide
  have c5 : multiplier5*D5*2*2348125 = factor*23168361360000000*875 := by decide
  rw [← two_mul, ← two_mul]
  change multiplier4*(D4*(2*pair _ _ _ _ _)) + multiplier5*(D5*(2*pair _ _ _ _ _)) = _
  unfold pair linear
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro U hU
  rw [(mem_powersetCard.mp hU).2]
  apply sum_congr rfl
  intro T hT
  rw [(mem_powersetCard.mp hT).2]
  unfold old4w old5w hu V4 V5 z Z
  simp only [show (0:ℤ) ≠ 14 by decide, show (0:ℤ) ≠ 15 by decide,
    show (0:ℤ) ≠ 16 by decide, show (0:ℤ) ≠ 17 by decide, ite_false, mul_zero, add_zero,
    mul_add, add_mul]
  congr 1
  · calc
      _ = (multiplier4*D4*2*34587520) *
        (rate (band (g U))*g U*c (band (g U))*k4 5 6 (U ∩ T).card*w T) := by ac_rfl
      _ = _ := by rw [c4]; ac_rfl
  · calc
      _ = (multiplier5*D5*2*2348125) *
        (rate (band (g U))*g U*k5 5 6 (U ∩ T).card*w T) := by ac_rfl
      _ = _ := by rw [c5]; ac_rfl

theorem formOldQuad (S : Finset α) (g : Finset α → ℤ) :
    multiplier4*pair k4 (five S) (five S) (old4w g) (old4w g) +
    multiplier5*pair k5 (five S) (five S) (old5w g) (old5w g) =
      factor * (4 * quad g S) := by
  have c4 : multiplier4*34587520*34587520 = factor*4*1916252370560 := by decide
  have c5 : multiplier5*2348125*2348125 = factor*4*3203136015625000 := by decide
  unfold pair quad
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro U hU
  rw [(mem_powersetCard.mp hU).2]
  apply sum_congr rfl
  intro V hV
  rw [(mem_powersetCard.mp hV).2]
  unfold old4w old5w hu V4 V5 z K
  simp only [show (0:ℤ) ≠ 14 by decide, show (0:ℤ) ≠ 15 by decide,
    show (0:ℤ) ≠ 16 by decide, show (0:ℤ) ≠ 17 by decide, ite_false, mul_zero, add_zero,
    mul_add]
  congr 1
  · calc
      _ = (multiplier4*34587520*34587520) *
        (rate (band (g U))*g U*rate (band (g V))*g V*c (band (g U))*c (band (g V))*k4 5 5 (U ∩ V).card) := by ac_rfl
      _ = _ := by rw [c4]; ac_rfl
  · calc
      _ = (multiplier5*2348125*2348125) *
        (rate (band (g U))*g U*rate (band (g V))*g V*k5 5 5 (U ∩ V).card) := by ac_rfl
      _ = _ := by rw [c5]; ac_rfl

theorem formOld (S : Finset α) (g w : Finset α → ℤ) :
    multiplier4*gainOld4 S g w + multiplier5*gainOld5 S g w = factor*costOld g w S := by
  unfold gainOld4 gainOld5 costOld
  rw [oldSymm4, oldSymm5, mul_sub, mul_sub, mul_sub]
  have hl := formOldLin S g w
  have hq := formOldQuad S g
  omega


/-- Whole rank-four square applied to the actual five- and six-level tests. -/
theorem centerOld4 (S : Finset α) (ground : S.card = 25) (g w : Finset α → ℤ) :
    gainOld4 S g w ≤ D4*D4*pair k4 (six S) (six S) w w := by
  unfold gainOld4
  apply centerFamily
  · exact levelDisjoint S 6 5 (by decide)
  · intro f
    exact positive4 ((six S) ∪ (five S)) id f ground
      (fun U hU => by
        rcases mem_union.mp hU with hU | hU <;> exact (mem_powersetCard.mp hU).1)
      (fun U hU => by
        rcases mem_union.mp hU with hU | hU
        · rw [id_eq, (mem_powersetCard.mp hU).2]; decide
        · rw [id_eq, (mem_powersetCard.mp hU).2]; decide)

/-- Rank-five square is centered only once, at the sum of the two types of tests. -/
theorem centerBoth5 (S : Finset α) (E : Finset (Finset α)) (ground : S.card = 25)
    (fit : E ⊆ S.powersetCard 8) (g w j : Finset α → ℤ) :
    gainOld5 S g w + gainNew5 (six S) E w j - mixDebit S E g j ≤
      D5*D5*pair k5 (six S) (six S) w w := by
  let F := five S
  let T := six S
  let v := fun U => if U ∈ F then old5w g U else new5w j U
  have hFE : Disjoint F E := (levelDisjoint S 5 8 (by decide)).mono_right fit
  have hTF : Disjoint T F := levelDisjoint S 6 5 (by decide)
  have hTE : Disjoint T E := (levelDisjoint S 6 8 (by decide)).mono_right fit
  have hT : Disjoint T (F ∪ E) := disjoint_union_right.mpr ⟨hTF,hTE⟩
  have pos : ∀ f : Finset α → ℤ, 0 ≤ pair k5 (T ∪ (F ∪ E)) (T ∪ (F ∪ E)) f f := by
    intro f
    refine positive5 (T ∪ (F ∪ E)) id f ground ?_ ?_
    · intro U hU
      rcases mem_union.mp hU with ht | hfe
      · exact (mem_powersetCard.mp ht).1
      · rcases mem_union.mp hfe with hf | he
        · exact (mem_powersetCard.mp hf).1
        · exact (mem_powersetCard.mp (fit he)).1
    · intro U hU
      rcases mem_union.mp hU with ht | hfe
      · rw [id_eq, (mem_powersetCard.mp ht).2]; decide
      · rcases mem_union.mp hfe with hf | he
        · rw [id_eq, (mem_powersetCard.mp hf).2]
        · rw [id_eq, (mem_powersetCard.mp (fit he)).2]; decide
  have hvF : ∀ U ∈ F, v U = old5w g U := fun U hU => ite_eq_left hU
  have hvE : ∀ U ∈ E, v U = new5w j U := fun U hU =>
    ite_eq_right (fun h => disjoint_left.mp hFE h hU)
  have H := centerFamily k5 T (F ∪ E) w v D5 hT pos
  rw [pair_right k5 T F E hFE, pair_left k5 F E T hFE,
    pair_left k5 F E (F ∪ E) hFE, pair_right k5 F F E hFE, pair_right k5 E F E hFE] at H
  rw [pair_change k5 T F (fun _ _ => rfl) hvF, pair_change k5 T E (fun _ _ => rfl) hvE,
    pair_change k5 F T hvF (fun _ _ => rfl), pair_change k5 E T hvE (fun _ _ => rfl),
    pair_change k5 F F hvF hvF, pair_change k5 F E hvF hvE,
    pair_change k5 E F hvE hvF, pair_change k5 E E hvE hvE] at H
  unfold gainOld5 gainNew5 mixDebit
  dsimp only [F,T] at H
  simp only [mul_add] at H ⊢
  omega

theorem centerNew8 (S : Finset α) (B E : Finset (Finset α)) (ground : S.card = 25)
    (fitB : B ⊆ S.powersetCard 9) (fitE : E ⊆ S.powersetCard 8) (j : Finset α → ℤ) :
    gainNew8 B E j ≤ D8*D8*pair k8 B B (fun _ => 1) (fun _ => 1) := by
  unfold gainNew8
  apply centerFamily
  · exact ((levelDisjoint S 9 8 (by decide)).mono_left fitB).mono_right fitE
  · intro f
    refine positive8 (B ∪ E) id f ground ?_ ?_
    · intro U hU
      rcases mem_union.mp hU with hU | hU
      · exact (mem_powersetCard.mp (fitB hU)).1
      · exact (mem_powersetCard.mp (fitE hU)).1
    · intro U hU
      rcases mem_union.mp hU with hU | hU
      · rw [id_eq, (mem_powersetCard.mp (fitB hU)).2]; decide
      · rw [id_eq, (mem_powersetCard.mp (fitE hU)).2]

/-- Combined form bound before any eight-incidence estimates; old and new rank-five
    costs appear once, and the mixed debit is retained. -/
theorem centerCombined (S : Finset α) (B E : Finset (Finset α)) (ground : S.card = 25)
    (fitB : B ⊆ S.powersetCard 9) (fitE : E ⊆ S.powersetCard 8) (g w j : Finset α → ℤ) :
    factor*costOld g w S + multiplier5*(gainNew5 (six S) E w j - mixDebit S E g j) +
      multiplier8*gainNew8 B E j ≤
    261600608578032617531285700000000000000 * pair k4 (six S) (six S) w w +
    46067201276047250374542297600000000000 * pair k5 (six S) (six S) w w +
    76596086810242724138401680000000000000000 * pair k8 B B (fun _ => 1) (fun _ => 1) := by
  have h4 := mul_le_mul_of_nonneg_left (centerOld4 S ground g w)
    (show 0 ≤ multiplier4 by decide)
  have h5 := mul_le_mul_of_nonneg_left (centerBoth5 S E ground fitE g w j)
    (show 0 ≤ multiplier5 by decide)
  have h8 := mul_le_mul_of_nonneg_left (centerNew8 S B E ground fitB fitE j)
    (show 0 ≤ multiplier8 by decide)
  have a4 : multiplier4*(D4*D4)=261600608578032617531285700000000000000 := by decide
  have a5 : multiplier5*(D5*D5)=46067201276047250374542297600000000000 := by decide
  have a8 : multiplier8*(D8*D8)=76596086810242724138401680000000000000000 := by decide
  rw [← mul_assoc] at h4
  -- The extra products only group scalar factors; no division is performed.
  rw [a4] at h4
  rw [← mul_assoc, a5] at h5
  rw [← mul_assoc, a8] at h8
  have hOld := formOld S g w
  simp only [mul_add,mul_sub] at h5 ⊢
  omega
end DoubleForms

namespace EightPrices
open Finset PositiveForms DoubleCenters DoubleForms
variable {α : Type*} [DecidableEq α]

def sqMass (E : Finset (Finset α)) (f : Finset α → ℤ) :=
  ∑ D ∈ E, f D*f D
def mass1 (E : Finset (Finset α)) (f : Finset α → ℤ) :=
  ∑ D ∈ E, f D
def relWeight (E : Finset (Finset α)) (f : Finset α → ℤ)
    (rel : Finset α → Finset α → ℤ) :=
  ∑ D ∈ E, ∑ R ∈ E, rel D R * (f D*f R)
def rel7 (D R : Finset α) : ℤ := if (D ∩ R).card=7 then 1 else 0

/-- General weighted sum of a constant, diagonal and overlap correction. -/
theorem kernelUpper (E : Finset (Finset α)) (f : Finset α → ℤ)
    (K : ℕ → ℕ → ℕ → ℤ) (rel : Finset α → Finset α → ℤ)
    (a b c : ℤ) (fn : ∀ D ∈ E, 0 ≤ f D)
    (point : ∀ D ∈ E, ∀ R ∈ E,
      K D.card R.card (D ∩ R).card ≤ a + (if D=R then b else 0) + c*rel D R) :
    pair K E E f f ≤ a*(mass1 E f*mass1 E f) + b*sqMass E f + c*relWeight E f rel := by
  have hdiag :
      (∑ D ∈ E, ∑ R ∈ E, (if D=R then b else 0)*(f D*f R)) =
        b*sqMass E f := by
    unfold sqMass
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro D hD
    rw [sum_eq_single_of_mem D hD]
    · simp
    · intro R hR hne
      rw [ite_eq_right (Ne.symm hne), zero_mul]
  have hconst :
      (∑ D ∈ E, ∑ R ∈ E, a*(f D*f R)) = a*(mass1 E f*mass1 E f) := by
    unfold mass1
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
  have hrel :
      (∑ D ∈ E, ∑ R ∈ E, c*rel D R*(f D*f R)) = c*relWeight E f rel := by
    unfold relWeight
    simp only [mul_sum, mul_assoc]
  have h := sum_le_sum (fun D hD => sum_le_sum (fun R hR =>
    mul_le_mul_of_nonneg_right (point D hD R hR) (mul_nonneg (fn D hD) (fn R hR))))
  change pair K E E f f ≤ _ at h
  simp only [add_mul, sum_add_distrib] at h
  rw [hdiag, hconst, hrel] at h
  exact h

theorem smallInter {D R : Finset α} (d : D.card=8) (r : R.card=8) (ne : D≠R) :
    (D ∩ R).card≤7 := by
  have le8 : (D ∩ R).card ≤ 8 := (card_le_card inter_subset_left).trans d.le
  by_contra h
  have eD : D ∩ R = D := eq_of_subset_of_card_le inter_subset_left (by omega)
  have eR : D ∩ R = R := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact ne (eD.symm.trans eR)

set_option maxRecDepth 2000 in
theorem k8off : ∀ i : Fin 8, k8 8 8 i ≤ 5005 := by decide

theorem k8diag : k8 8 8 8 = 680680 := by decide
theorem k8seven : k8 8 8 7 = -40040 := by decide

theorem rank8Quad (E : Finset (Finset α)) (f : Finset α → ℤ)
    (size : ∀ D ∈ E, D.card=8) (fn : ∀ D ∈ E, 0≤f D)
    (share : Finset α → Finset α → ℤ)
    (sh : ∀ D ∈ E, ∀ R ∈ E, share D R = 0 ∨
      (share D R = 1 ∧ D≠R ∧ (D ∩ R).card=7))
    (ov : mass1 E f*mass1 E f ≤ 6220*mass1 E f + 9*relWeight E f share) :
    pair k8 E E f f ≤ 675675*sqMass E f + 5005*6220*mass1 E f := by
  have H := kernelUpper E f k8 share 5005 675675 (-45045) fn (by
    intro D hD R hR
    rw [size D hD, size R hR]
    rcases sh D hD R hR with z | ⟨one,ne,i⟩
    · rw [z, mul_zero, add_zero]
      by_cases h : D=R
      · subst R
        rw [ite_eq_left rfl, inter_self, size D hD, k8diag]
        decide
      · rw [ite_eq_right h, add_zero]
        exact k8off ⟨(D ∩ R).card, Nat.lt_succ_of_le (smallInter (size D hD) (size R hR) h)⟩
    · rw [one, i, ite_eq_right ne, k8seven]
      decide)
  omega

set_option maxRecDepth 2000 in
theorem k5off : ∀ i : Fin 8, 1000*k5 8 8 i ≤ 2790720*(165 + if i=7 then 4930 else 0) := by decide

theorem k5diag : 1000*k5 8 8 8 ≤ 2790720*22360 := by decide

theorem rank5Quad (E : Finset (Finset α)) (f : Finset α → ℤ)
    (size : ∀ D ∈ E, D.card=8) (fn : ∀ D ∈ E, 0≤f D)
    (ov : mass1 E f*mass1 E f ≤ 1555*mass1 E f + 9*relWeight E f rel7) :
    1000*pair k5 E E f f ≤ 2790720*(22195*sqMass E f + 165*1555*mass1 E f +
      6415*relWeight E f rel7) := by
  have H := kernelUpper E f (fun a b i => 1000*k5 a b i) rel7
    (2790720*165) (2790720*22195) (2790720*4930) fn (by
      intro D hD R hR
      rw [size D hD, size R hR]
      unfold rel7
      by_cases h : D=R
      · subst R
        rw [ite_eq_left rfl, inter_self, size D hD]
        decide
      · rw [ite_eq_right h, add_zero]
        have hi : (D ∩ R).card≤7 := smallInter (size D hD) (size R hR) h
        have h' := k5off ⟨(D ∩ R).card, by omega⟩
        by_cases hh : (D ∩ R).card=7
        · have h'' : (⟨(D ∩ R).card, by omega⟩ : Fin 8) = 7 := Fin.ext hh
          rw [h'', ite_eq_left rfl] at h'
          rw [hh, ite_eq_left rfl]
          exact h'
        · have h'' : (⟨(D ∩ R).card, by omega⟩ : Fin 8) ≠ 7 := fun he => hh (congrArg Fin.val he)
          rw [ite_eq_right h''] at h'
          rw [ite_eq_right hh]
          exact h')
  have e : pair (fun a b i => 1000*k5 a b i) E E f f = 1000*pair k5 E E f f := by
    unfold pair
    simp only [mul_sum, mul_assoc]
  rw [e] at H
  omega

/-- All rounded constants and slopes used for the two tests on eight-sets. -/
def cMilli (j : ℤ) : ℤ := if j=13 then 2988 else if j=14 then 8577 else if j=15 then 15545
  else if j=16 then 20752 else if j=17 then 28393 else 0
def sMilli (j : ℤ) : ℤ := if j=13 then 114 else if j=14 then 276 else if j=15 then 435
  else if j=16 then 508 else if j=17 then 663 else 0
def Ccredit (g j : ℤ) : ℤ :=
  100000*(cMilli j - sMilli j*(g+5-j)) - 1011*z j*rate (band g)*g

def r8 (j : ℤ) : ℤ :=
  multiplier8*(2*100*680680*y j*(9*41850*j-527*2212)
    -711450*675675*y j*y j -711450*5005*6220*y j)
def slope8 (j : ℤ) : ℤ :=
  multiplier8*2*100*680680*2295*y j

def r5 (j : ℤ) : ℤ :=
  multiplier5*(2000*234812500*(4*185763*2790720)*z j*(24740*56*(j-1)-2*801*8708)
    -8*234812500*234812500*2790720*z j*(22195*z j+165*1555))

theorem priceCheck : ∀ n : Fin 5,
    let j := (n.val : ℤ)+13
    8000*r8 j + 711450*r5 j ≥ 8000*711450*(grandScale/1000)*56*cMilli j ∧
    slope8 j ≤ 711450*(grandScale/1000)*sMilli j ∧
    0≤y j ∧ 0≤z j ∧ z j≤5*(j-1) := by decide

theorem neighborCoefficient :
    (5:ℤ)*8*234812500*234812500*2790720*6415 ≤
      2000*234812500*(4*185763*2790720)*24740*7 := by decide

theorem containedCoefficient :
    multiplier5*16000*234812500*2348125*k5 8 5 5 ≤ 8000*(grandScale/100000000)*1011 := by decide


theorem priceCases (j : ℤ) (hj : 13≤j ∧ j≤17) :
    8000*r8 j + 711450*r5 j ≥ 8000*711450*(grandScale/1000)*56*cMilli j ∧
    slope8 j ≤ 711450*(grandScale/1000)*sMilli j ∧
    0≤y j ∧ 0≤z j ∧ z j≤5*(j-1) := by
  have h : (j-13).toNat < 5 := by omega
  have p := priceCheck ⟨(j-13).toNat,h⟩
  have eq : ((j-13).toNat : ℤ)+13=j := by omega
  simpa only [eq] using p

/- Cross coefficient normalized against the nearest eight-set incidence
    and the sum of all extra five-face memberships. -/
set_option maxRecDepth 2000 in
theorem k8crossCheck : ∀ i : Fin 9,
    680680*(9*41850*(if i=8 then 1 else 0)-527-2295*(if i=8 then 0 else ((i.val.choose 5 : ℕ) : ℤ))) ≤
      711450*k8 8 9 i := by decide

theorem rank8crossPoint (D C : Finset α) (d : D.card=8) (b : C.card=9) :
    680680*(9*41850*(if D⊆C then 1 else 0)-527-
      2295*(if D⊆C then 0 else (((D∩C).card.choose 5 : ℕ) : ℤ))) ≤
      711450*k8 D.card C.card (D∩C).card := by
  have hi : (D∩C).card≤8 := (card_le_card inter_subset_left).trans d.le
  let i : Fin 9 := ⟨(D∩C).card, by omega⟩
  have h := k8crossCheck i
  have eq : i=8 ↔ D⊆C := by
    constructor
    · intro he
      have hi' : (D∩C).card=8 := congrArg Fin.val he
      have hu : D∩C=D := eq_of_subset_of_card_le inter_subset_left (by omega)
      intro x hx
      exact (mem_inter.mp (hu.symm ▸ hx)).2
    · intro sub
      apply Fin.ext
      change (D∩C).card=8
      rw [inter_eq_left.mpr sub,d]
  rw [d,b]
  simpa only [eq,i] using h

def Hface (D : Finset α) (g : Finset α→ℤ) (j : ℤ) : ℤ :=
  ∑ U ∈ D.powersetCard 5, (g U+5-j)

def crossIncidence (B : Finset (Finset α)) (D : Finset α) (j : ℤ) (g : Finset α→ℤ) : Prop :=
  (∑ C ∈ B, (if D⊆C then 1 else 0 : ℤ))=j ∧
  (∑ C ∈ B, (if D⊆C then 0 else (((D∩C).card.choose 5 : ℕ) : ℤ)))=Hface D g j

theorem crossSum8 (B : Finset (Finset α)) (D : Finset α)
    (d : D.card=8) (b : ∀ C∈B,C.card=9) (m : B.card=2212)
    (g : Finset α→ℤ) (j : ℤ) (inc : crossIncidence B D j g) :
    680680*(9*41850*j-527*2212-2295*Hface D g j) ≤
      711450*(∑ C∈B,k8 D.card C.card (D∩C).card) := by
  have H := sum_le_sum (fun C hC => rank8crossPoint D C d (b C hC))
  simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, m] at H
  rw [inc.1, inc.2] at H
  exact H

theorem rank8Cross (B E : Finset (Finset α)) (g j : Finset α→ℤ)
    (sizeE : ∀ D∈E,D.card=8) (sizeB : ∀ C∈B,C.card=9) (m : B.card=2212)
    (hi : ∀ D∈E,crossIncidence B D (j D) g) (range : ∀ D∈E,13≤j D ∧ j D≤17) :
    (∑ D ∈ E, 680680*y (j D)*(9*41850*j D-527*2212-2295*Hface D g (j D))) ≤
      711450 * pair k8 E B (new8w j) (fun _ => 1) := by
  have H := sum_le_sum (fun D hD => mul_le_mul_of_nonneg_left
    (crossSum8 B D (sizeE D hD) sizeB m g (j D) (hi D hD))
    (priceCases (j D) (range D hD)).2.2.1)
  unfold pair new8w V8
  simp only [mul_one, mul_sum]
  refine le_trans ?_ (H.trans_eq ?_)
  · apply le_of_eq
    apply sum_congr rfl
    intro D _
    ac_rfl
  · simp only [mul_sum]
    apply sum_congr rfl
    intro D hD
    apply sum_congr rfl
    intro C hC
    ac_rfl


noncomputable def q (i : ℕ) : ℤ := if i < 5 then max 0 (k5 8 5 i) else 0
def Hcontain (D : Finset α) (g : Finset α→ℤ) : ℤ :=
  ∑ U ∈ D.powersetCard 5, hu (g U)
def wcontain (D : Finset α) (w : Finset α→ℤ) : ℤ :=
  ∑ T ∈ D.powersetCard 6, w T
noncomputable def rawOld (S D : Finset α) (g : Finset α→ℤ) : ℤ :=
  ∑ U ∈ five S, k5 8 5 (D∩U).card*hu (g U)
noncomputable def rawLinear (S D : Finset α) (w : Finset α→ℤ) : ℤ :=
  ∑ T ∈ six S, k5 8 6 (D∩T).card*w T

theorem qn (i : ℕ) : 0≤q i := by
  unfold q
  split
  · exact le_max_left _ _
  · decide

theorem qcheck : ∀ i : Fin 7,
    (4*185763*2790720)*(24740*(if i=6 then 1 else 0)-801) ≤
       4*D5*k5 8 6 i - 2348125*260*drop q i := by decide

theorem rateCap : ∀ x : Fin 11, rate x≤260 := by decide

theorem cutFaces (S D : Finset α) (fit : D⊆S) (r : ℕ) :
    (S.powersetCard r).filter (· ⊆ D) = D.powersetCard r := by
  ext U
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨Finset.Subset.trans h.1 fit,h.2⟩,h.1⟩⟩

theorem fullInterRight {D U : Finset α} {r : ℕ} (h : U.card=r) :
    (D∩U).card=r ↔ U⊆D := by
  constructor
  · intro e
    have h' : D∩U=U := eq_of_subset_of_card_le inter_subset_right (by omega)
    intro x hx
    exact (mem_inter.mp (h'.symm ▸ hx)).1
  · intro sub
    rw [inter_eq_right.mpr sub,h]

theorem oldNewMix (S D : Finset α) (fit : D⊆S) (g : Finset α→ℤ)
    (gn : ∀ U∈five S, 0≤g U) :
    rawOld S D g ≤ k5 8 5 5*Hcontain D g + 260*(∑ U∈five S,q (D∩U).card*g U) := by
  have hp : ∀ U∈five S,
      k5 8 5 (D∩U).card*hu (g U) ≤
      (if U⊆D then k5 8 5 5*hu (g U) else 0) + 260*(q (D∩U).card*g U) := by
    intro U hU
    have hu' : U.card=5 := (mem_powersetCard.mp hU).2
    by_cases h : U⊆D
    · rw [ite_eq_left h, inter_eq_right.mpr h, hu']
      have hq : q 5=0 := by decide
      rw [hq, zero_mul, mul_zero, add_zero]
    · rw [ite_eq_right h, zero_add]
      have hc : (D∩U).card<5 := by
        have h' : (D∩U).card≤5 := (card_le_card inter_subset_right).trans hu'.le
        have ne : (D∩U).card ≠ 5 := fun e => h ((fullInterRight (D := D) hu').mp e)
        omega
      have hb : k5 8 5 (D∩U).card ≤ q (D∩U).card := by
        unfold q
        rw [ite_eq_left hc]
        exact le_max_right _ _
      refine le_trans (mul_le_mul_of_nonneg_right hb (huNonneg _ (gn U hU))) ?_
      unfold hu
      have hrate := mul_le_mul_of_nonneg_right (rateCap (band (g U))) (gn U hU)
      have hq := mul_le_mul_of_nonneg_left hrate (qn (D∩U).card)
      exact hq.trans_eq (by ac_rfl)
  have H := sum_le_sum hp
  unfold rawOld Hcontain
  unfold five at H
  rw [sum_add_distrib, ← sum_filter, cutFaces S D fit, ← mul_sum, ← mul_sum] at H
  exact H

theorem rank5Adjusted (S D : Finset α) (fit : D⊆S) (g w : Finset α→ℤ)
    (gn : ∀ U∈five S, 0≤g U) (wn : ∀ T∈six S,0≤w T)
    (total : ∑ T∈six S,w T=8708)
    (del : (∑ U∈five S,q (D∩U).card*(4*g U)) =
      ∑ T∈six S,drop q (D∩T).card*w T) :
    (4*185763*2790720)*(24740*wcontain D w -801*8708) -
      4*2348125*k5 8 5 5*Hcontain D g ≤
      4*(D5*rawLinear S D w-2348125*rawOld S D g) := by
  have hmix := oldNewMix S D fit g gn
  have hdel : 4*(∑ U∈five S,q (D∩U).card*g U) =
      ∑ T∈six S,drop q (D∩T).card*w T := by
    rw [← del,mul_sum]
    apply sum_congr rfl
    intro U hU
    ac_rfl
  have hM := mul_le_mul_of_nonneg_left hmix (show (0:ℤ)≤4*2348125 by decide)
  rw [mul_add] at hM
  have eM : (4*2348125)*(260*(∑ U∈five S,q (D∩U).card*g U)) =
      2348125*260*(∑ T∈six S,drop q (D∩T).card*w T) := by rw [← hdel]; ac_rfl
  rw [eM] at hM
  have hp : ∀ T∈six S,
      (4*185763*2790720)*(24740*(if T⊆D then 1 else 0)-801)*w T ≤
      (4*D5*k5 8 6 (D∩T).card-2348125*260*drop q (D∩T).card)*w T := by
    intro T hT
    have ht : T.card=6 := (mem_powersetCard.mp hT).2
    have hcard : (D∩T).card≤6 := (card_le_card inter_subset_right).trans ht.le
    let i : Fin 7 := ⟨(D∩T).card, by omega⟩
    have h := qcheck i
    have e : i=6 ↔ T⊆D := by
      rw [← fullInterRight (D := D) ht]
      exact ⟨fun he => congrArg Fin.val he,fun he => Fin.ext he⟩
    have h' : (4*185763*2790720)*(24740*(if T⊆D then 1 else 0)-801) ≤
        4*D5*k5 8 6 (D∩T).card -2348125*260*drop q (D∩T).card := by
      simpa only [e,i] using h
    exact mul_le_mul_of_nonneg_right h' (wn T hT)
  have H := sum_le_sum hp
  -- Expand the incidence indicator through the actual six-faces of D.
  simp only [sub_mul,mul_sub,mul_assoc, ← mul_sum, sum_sub_distrib] at H
  have e : (∑ T∈six S, (if T⊆D then 1 else 0:ℤ)*w T)=wcontain D w := by
    unfold wcontain
    simp only [ite_mul,one_mul,zero_mul,← sum_filter]
    exact congrArg (fun L => ∑ T ∈ L,w T) (cutFaces S D fit 6)
  rw [e,total] at H
  unfold rawLinear
  simp only [mul_sub,mul_assoc] at hM H ⊢
  omega


theorem gain8Bound (B E : Finset (Finset α)) (g j : Finset α→ℤ)
    (sizeE : ∀ D∈E,D.card=8) (sizeB : ∀ C∈B,C.card=9) (m : B.card=2212)
    (inc : ∀ D∈E,crossIncidence B D (j D) g) (range : ∀ D∈E,13≤j D ∧ j D≤17)
    (share : Finset α→Finset α→ℤ)
    (sh : ∀ D∈E, ∀ R∈E, share D R=0 ∨
      (share D R=1 ∧ D≠R ∧ (D∩R).card=7))
    (ov : mass1 E (new8w j)*mass1 E (new8w j) ≤
      6220*mass1 E (new8w j)+9*relWeight E (new8w j) share) :
    (∑ D∈E, (r8 (j D)-slope8 (j D)*Hface D g (j D))) ≤
      711450*multiplier8*gainNew8 B E j := by
  have hC := rank8Cross B E g j sizeE sizeB m inc range
  have hQ := rank8Quad E (new8w j) sizeE
    (fun D hD => (priceCases (j D) (range D hD)).2.2.1) share sh ov
  have hSymm : pair k8 B E (fun _ => 1) (new8w j) =
      pair k8 E B (new8w j) (fun _ => 1) :=
    pair_symm _ _ _ _ _ (fun C hC D hD => symm8 _ _ _ (Or.inr (sizeB C hC))
      (Or.inl (sizeE D hD)) (card_le_card inter_subset_left) (card_le_card inter_subset_right))
  let X := ∑ D∈E, 680680*y (j D)*(9*41850*j D-527*2212-2295*Hface D g (j D))
  let Q := 675675*sqMass E (new8w j)+5005*6220*mass1 E (new8w j)
  have he : (∑ D∈E,(r8 (j D)-slope8 (j D)*Hface D g (j D))) =
      multiplier8*(2*100*X-711450*Q) := by
    unfold X Q sqMass mass1
    simp only [mul_sub,mul_add,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro D hD
    unfold r8 slope8 new8w V8
    grind
  rw [he]
  change X ≤ _ at hC
  change _ ≤ Q at hQ
  unfold gainNew8 D8 at *
  rw [hSymm]
  -- All scalar coefficients are positive integers; linear arithmetic can clear them.
  unfold multiplier8 at *
  simp only [mul_sub,mul_add,mul_assoc] at *
  omega


def N5 : ℤ := 234812500
def h5 : ℤ := 4*185763*2790720
noncomputable def oldDebitCoeff : ℤ := multiplier5*16000*N5*2348125*k5 8 5 5

omit [DecidableEq α] in
theorem new5Weight (j : Finset α→ℤ) (D : Finset α) : new5w j D = N5*z (j D) := by
  unfold new5w V5 N5
  rw [show rate (band 0)=0 by decide, zero_mul,zero_add,← mul_assoc]
  rfl

omit [DecidableEq α] in
theorem old5Weight (g : Finset α→ℤ) (U : Finset α) : old5w g U = 2348125*hu (g U) := by
  unfold old5w V5 hu
  rw [show z 0=0 by decide,mul_zero,add_zero]

theorem new5Linear (S : Finset α) (E : Finset (Finset α)) (j w : Finset α→ℤ)
    (d : ∀ D∈E,D.card=8) :
    pair k5 E (six S) (new5w j) w =
      N5*(∑ D∈E,z (j D)*rawLinear S D w) := by
  unfold pair rawLinear
  simp only [mul_sum]
  apply sum_congr rfl
  intro D hD
  rw [new5Weight, d D hD]
  apply sum_congr rfl
  intro T hT
  rw [(mem_powersetCard.mp hT).2]
  ac_rfl

theorem new5Mixed (S : Finset α) (E : Finset (Finset α)) (j g : Finset α→ℤ)
    (d : ∀ D∈E,D.card=8) :
    pair k5 E (five S) (new5w j) (old5w g) =
      N5*2348125*(∑ D∈E,z (j D)*rawOld S D g) := by
  unfold pair rawOld
  simp only [mul_sum]
  apply sum_congr rfl
  intro D hD
  rw [new5Weight, d D hD]
  apply sum_congr rfl
  intro U hU
  rw [old5Weight, (mem_powersetCard.mp hU).2]
  ac_rfl

theorem new5Quad (E : Finset (Finset α)) (j : Finset α→ℤ) :
    pair k5 E E (new5w j) (new5w j) = N5*N5*pair k5 E E (fun D=>z (j D)) (fun D=>z (j D)) := by
  rw [pair_change _ _ _ (fun D _=>new5Weight j D) (fun D _=>new5Weight j D),pair_scale]

def neighbors (E : Finset (Finset α)) (j : Finset α→ℤ) (D : Finset α) : ℤ :=
  ∑ R∈E, if (D∩R).card=7 then j R-1 else 0
def neighborMass (E : Finset (Finset α)) (j : Finset α→ℤ) : ℤ :=
  ∑ D∈E,z (j D)*neighbors E j D

theorem neighborsNonneg (E : Finset (Finset α)) (j : Finset α→ℤ)
    (range : ∀ D∈E,13≤j D ∧ j D≤17) : 0≤neighborMass E j := by
  unfold neighborMass neighbors
  apply sum_nonneg
  intro D hD
  refine mul_nonneg (priceCases (j D) (range D hD)).2.2.2.1 (sum_nonneg ?_)
  intro R hR
  have h := range R hR
  split <;> omega

/-- In the ordered pair sum, every z_j is at most 5*(j-1). -/
theorem neighborPay (E : Finset (Finset α)) (j : Finset α→ℤ)
    (range : ∀ D∈E,13≤j D ∧ j D≤17) :
    relWeight E (fun D=>z (j D)) rel7 ≤ 5*neighborMass E j := by
  unfold relWeight neighborMass neighbors rel7
  simp only [mul_sum]
  apply sum_le_sum
  intro D hD
  apply sum_le_sum
  intro R hR
  have hp := mul_le_mul_of_nonneg_left (priceCases (j R) (range R hR)).2.2.2.2
    (priceCases (j D) (range D hD)).2.2.2.1
  by_cases hh : (D∩R).card=7
  · rw [ite_eq_left hh, ite_eq_left hh,one_mul]
    exact hp.trans_eq (by ac_rfl)
  · rw [ite_eq_right hh,ite_eq_right hh,zero_mul,mul_zero,mul_zero]

theorem gain5LinearBound (S : Finset α) (E : Finset (Finset α)) (g w j : Finset α→ℤ)
    (fit : E⊆S.powersetCard 8) (range : ∀ D∈E,13≤j D ∧ j D≤17)
    (gn : ∀ U∈five S,0≤g U) (wn : ∀ T∈six S,0≤w T)
    (total : ∑ T∈six S,w T=8708)
    (del : ∀ D∈E, (∑ U∈five S,q (D∩U).card*(4*g U)) =
      ∑ T∈six S,drop q (D∩T).card*w T)
    (neigh : ∀ D∈E,56*(j D-1)+7*neighbors E j D ≤2*wcontain D w) :
    (∑ D∈E, 2*N5*z (j D) *
      (h5*(24740*(56*(j D-1)+7*neighbors E j D)-2*801*8708) -
        8*2348125*k5 8 5 5*Hcontain D g)) ≤
      16*N5*(D5*(∑ D∈E,z (j D)*rawLinear S D w) -
        2348125*(∑ D∈E,z (j D)*rawOld S D g)) := by
  have hp : ∀ D∈E, h5*(24740*(56*(j D-1)+7*neighbors E j D)-2*801*8708) -
      8*2348125*k5 8 5 5*Hcontain D g ≤
      8*(D5*rawLinear S D w-2348125*rawOld S D g) := by
    intro D hD
    have h := rank5Adjusted S D (mem_powersetCard.mp (fit hD)).1 g w gn wn total (del D hD)
    have hn := neigh D hD
    unfold h5 D5 at *
    have hFull : k5 8 5 5=1113840 := by decide
    rw [hFull] at h ⊢
    simp only [mul_add,mul_sub] at *
    omega
  have H := sum_le_sum (fun D hD => mul_le_mul_of_nonneg_left (hp D hD)
    (mul_nonneg (show 0≤2*N5 by decide) (priceCases (j D) (range D hD)).2.2.2.1))
  refine le_trans H (le_of_eq ?_)
  simp only [mul_sub, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro D hD
  grind

theorem gain5Bound (S : Finset α) (E : Finset (Finset α)) (g w j : Finset α→ℤ)
    (fit : E⊆S.powersetCard 8) (range : ∀ D∈E,13≤j D ∧ j D≤17)
    (gn : ∀ U∈five S,0≤g U) (wn : ∀ T∈six S,0≤w T)
    (total : ∑ T∈six S,w T=8708)
    (del : ∀ D∈E, (∑ U∈five S,q (D∩U).card*(4*g U)) =
      ∑ T∈six S,drop q (D∩T).card*w T)
    (neigh : ∀ D∈E,56*(j D-1)+7*neighbors E j D ≤2*wcontain D w)
    (ov : mass1 E (fun D=>z (j D))*mass1 E (fun D=>z (j D)) ≤
      1555*mass1 E (fun D=>z (j D))+9*relWeight E (fun D=>z (j D)) rel7) :
    (∑ D∈E,(r5 (j D)-oldDebitCoeff*z (j D)*Hcontain D g)) ≤
      8000*multiplier5*(gainNew5 (six S) E w j-mixDebit S E g j) := by
  have d : ∀ D∈E,D.card=8 := fun D hD=>(mem_powersetCard.mp (fit hD)).2
  have hL := gain5LinearBound S E g w j fit range gn wn total del neigh
  have hQ := rank5Quad E (fun D=>z (j D)) d
    (fun D hD => (priceCases (j D) (range D hD)).2.2.2.1) ov
  have hAvec := neighborPay E j range
  have hNeed := mul_le_mul_of_nonneg_right neighborCoefficient (neighborsNonneg E j range)
  let Z := fun D=>z (j D)
  let P := relWeight E Z rel7
  let A := neighborMass E j
  have hPay : 8*N5*N5*2790720*6415*P ≤ 2000*N5*h5*24740*7*A := by
    change P≤5*A at hAvec
    change _ ≤ _ at hNeed
    unfold N5 h5
    omega
  have hsL : pair k5 (six S) E w (new5w j) = pair k5 E (six S) (new5w j) w :=
    pair_symm _ _ _ _ _ (fun _T hT _D hD=>symm5 _ _ _
      (Or.inr (Or.inl (mem_powersetCard.mp hT).2)) (Or.inr (Or.inr (d _ hD)))
      (card_le_card inter_subset_left) (card_le_card inter_subset_right))
  have hsM : pair k5 (five S) E (old5w g) (new5w j) = pair k5 E (five S) (new5w j) (old5w g) :=
    pair_symm _ _ _ _ _ (fun _U hU _D hD=>symm5 _ _ _
      (Or.inl (mem_powersetCard.mp hU).2) (Or.inr (Or.inr (d _ hD)))
      (card_le_card inter_subset_left) (card_le_card inter_subset_right))
  have eL : (∑ D∈E, 2*N5*z (j D) *
      (h5*(24740*(56*(j D-1)+7*neighbors E j D)-2*801*8708) -
        8*2348125*k5 8 5 5*Hcontain D g)) =
      2*N5*h5*(∑ D∈E,z (j D)*(24740*56*(j D-1)-2*801*8708)) +
      2*N5*h5*24740*7*A -
      16*N5*2348125*k5 8 5 5*(∑ D∈E,z (j D)*Hcontain D g) := by
    unfold A neighborMass
    simp only [mul_add,mul_sub,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro D hD
    grind
  rw [eL] at hL
  unfold gainNew5 mixDebit
  rw [hsL,hsM,new5Linear S E j w d,new5Mixed S E j g d,new5Quad]
  let X := ∑ D∈E,z (j D)*(24740*56*(j D-1)-2*801*8708)
  let Y := ∑ D∈E,z (j D)*Hcontain D g
  let Q := 22195*sqMass E Z+165*1555*mass1 E Z
  have e : (∑ D∈E,(r5 (j D)-oldDebitCoeff*z (j D)*Hcontain D g)) =
    multiplier5*(2000*N5*h5*X - 8*N5*N5*2790720*Q -
      16000*N5*2348125*k5 8 5 5*Y) := by
    unfold X Y Q sqMass mass1 Z
    simp only [mul_sum,mul_add,mul_sub,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro D hD
    unfold r5 oldDebitCoeff N5 h5
    grind
  rw [e]
  change (2*N5*h5*X+2*N5*h5*24740*7*A-16*N5*2348125*k5 8 5 5*Y) ≤ _ at hL
  change _ ≤ 2790720*(Q+6415*P) at hQ
  unfold N5 h5 D5 multiplier5 at *
  have hFull : k5 8 5 5=1113840 := by decide
  rw [hFull] at hL ⊢
  simp only [mul_sub,mul_add,mul_assoc] at *
  omega


omit [DecidableEq α] in
theorem sumCreditD (D : Finset α) (d : D.card=8) (g : Finset α→ℤ) (j : ℤ) :
    (∑ U∈D.powersetCard 5,Ccredit (g U) j) =
      100000*(56*cMilli j-sMilli j*Hface D g j)-1011*z j*Hcontain D g := by
  unfold Ccredit Hface Hcontain hu
  simp only [mul_sub, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_powersetCard, d]
  have e : ((8:ℕ).choose 5 : ℤ)=56 := by decide
  rw [e]
  simp only [mul_sum,mul_assoc,mul_left_comm,mul_comm]

omit [DecidableEq α] in
theorem priceNewD (D : Finset α) (d : D.card=8) (g : Finset α→ℤ) (j : ℤ)
    (range : 13≤j ∧ j≤17) (surplus : ∀ U∈D.powersetCard 5,0≤g U+5-j)
    (gn : ∀ U∈D.powersetCard 5,0≤g U) :
    8000*711450*(grandScale/100000000)*(∑ U∈D.powersetCard 5,Ccredit (g U) j) ≤
      8000*(r8 j-slope8 j*Hface D g j)+
      711450*(r5 j-oldDebitCoeff*z j*Hcontain D g) := by
  have p := priceCases j range
  have hn : 0≤Hface D g j := sum_nonneg surplus
  have hcn : 0≤Hcontain D g := sum_nonneg (fun U hU=>huNonneg _ (gn U hU))
  have hz := mul_nonneg p.2.2.2.1 hcn
  have hs := mul_le_mul_of_nonneg_right p.2.1 hn
  have hc := mul_le_mul_of_nonneg_right containedCoefficient hz
  have hconst := p.1
  rw [sumCreditD D d]
  change oldDebitCoeff*(z j*Hcontain D g) ≤ _ at hc
  unfold grandScale at *
  simp only [mul_sub,mul_assoc] at *
  omega

theorem gainNewBound (S : Finset α) (B E : Finset (Finset α)) (g w j : Finset α→ℤ)
    (fitB : B⊆S.powersetCard 9) (fitE : E⊆S.powersetCard 8) (m : B.card=2212)
    (inc : ∀ D∈E,crossIncidence B D (j D) g) (range : ∀ D∈E,13≤j D ∧ j D≤17)
    (gn : ∀ U∈five S,0≤g U) (wn : ∀ T∈six S,0≤w T)
    (surplus : ∀ D∈E,∀ U∈D.powersetCard 5,0≤g U+5-j D)
    (total : ∑ T∈six S,w T=8708)
    (del : ∀ D∈E, (∑ U∈five S,q (D∩U).card*(4*g U)) =
      ∑ T∈six S,drop q (D∩T).card*w T)
    (neigh : ∀ D∈E,56*(j D-1)+7*neighbors E j D ≤2*wcontain D w)
    (share : Finset α→Finset α→ℤ)
    (sh : ∀ D∈E, ∀ R∈E, share D R=0 ∨ (share D R=1 ∧ D≠R ∧ (D∩R).card=7))
    (ov8 : mass1 E (new8w j)*mass1 E (new8w j) ≤
      6220*mass1 E (new8w j)+9*relWeight E (new8w j) share)
    (ov5 : mass1 E (fun D=>z (j D))*mass1 E (fun D=>z (j D)) ≤
      1555*mass1 E (fun D=>z (j D))+9*relWeight E (fun D=>z (j D)) rel7) :
    (grandScale/100000000)*(∑ D∈E,∑ U∈D.powersetCard 5,Ccredit (g U) (j D)) ≤
      multiplier5*(gainNew5 (six S) E w j-mixDebit S E g j)+multiplier8*gainNew8 B E j := by
  have d : ∀ D∈E,D.card=8 := fun D hD=>(mem_powersetCard.mp (fitE hD)).2
  have h8 := gain8Bound B E g j d (fun C hC=>(mem_powersetCard.mp (fitB hC)).2) m inc range share sh ov8
  have h5 := gain5Bound S E g w j fitE range gn wn total del neigh ov5
  have hpoint : ∀ D∈E,
      8000*711450*(grandScale/100000000)*(∑ U∈D.powersetCard 5,Ccredit (g U) (j D)) ≤
      8000*(r8 (j D)-slope8 (j D)*Hface D g (j D))+
      711450*(r5 (j D)-oldDebitCoeff*z (j D)*Hcontain D g) := by
    intro D hD
    exact priceNewD D (d D hD) g (j D) (range D hD) (surplus D hD) (fun U hU =>
      gn U (mem_powersetCard.mpr ⟨Finset.Subset.trans (mem_powersetCard.mp hU).1
        (mem_powersetCard.mp (fitE hD)).1,(mem_powersetCard.mp hU).2⟩))
  have h := sum_le_sum hpoint
  simp only [← mul_sum,sum_add_distrib] at h
  unfold grandScale at *
  simp only [mul_assoc] at *
  omega

/-- All three centered forms pay actual A and C prices. The physical incidence
    and deletion inputs are explicit; no premise assumes the global cancellation
    or the local routing inequality. -/
theorem globalCredit (S : Finset α) (B E : Finset (Finset α)) (g w j : Finset α→ℤ)
    (ground : S.card=25) (fitB : B⊆S.powersetCard 9) (fitE : E⊆S.powersetCard 8)
    (m : B.card=2212) (inc : ∀ D∈E,crossIncidence B D (j D) g)
    (range : ∀ D∈E,13≤j D ∧ j D≤17)
    (gn : ∀ U∈five S,0≤g U) (wn : ∀ T∈six S,0≤w T)
    (surplus : ∀ D∈E,∀ U∈D.powersetCard 5,0≤g U+5-j D)
    (total : ∑ T∈six S,w T=8708)
    (link : ∀ U∈five S,∑ T∈(six S).filter (U⊆·),w T=4*g U)
    (del : ∀ D : Finset α,∀ M : ℕ→ℤ,
      (∑ U∈five S,M (D∩U).card*(4*g U))=∑ T∈six S,drop M (D∩T).card*w T)
    (neigh : ∀ D∈E,56*(j D-1)+7*neighbors E j D ≤2*wcontain D w)
    (share : Finset α→Finset α→ℤ)
    (sh : ∀ D∈E, ∀ R∈E, share D R=0 ∨ (share D R=1 ∧ D≠R ∧ (D∩R).card=7))
    (ov8 : mass1 E (new8w j)*mass1 E (new8w j) ≤
      6220*mass1 E (new8w j)+9*relWeight E (new8w j) share)
    (ov5 : mass1 E (fun D=>z (j D))*mass1 E (fun D=>z (j D)) ≤
      1555*mass1 E (fun D=>z (j D))+9*relWeight E (fun D=>z (j D)) rel7) :
    factor*(∑ U∈five S,Acredit (g U))+
      (grandScale/100000000)*(∑ D∈E,∑ U∈D.powersetCard 5,Ccredit (g U) (j D)) ≤
    261600608578032617531285700000000000000 * pair k4 (six S) (six S) w w +
    46067201276047250374542297600000000000 * pair k5 (six S) (six S) w w +
    76596086810242724138401680000000000000000 * pair k8 B B (fun _=>1) (fun _=>1) := by
  have old := mul_le_mul_of_nonneg_left (oldCredit g w gn wn total link
      (fun U _=>del U (Q (band (g U))))) (show 0≤factor by decide)
  have new := gainNewBound S B E g w j fitB fitE m inc range gn wn surplus total
    (fun D _=>del D q) neigh share sh ov8 ov5
  have center := centerCombined S B E ground fitB fitE g w j
  omega

end EightPrices



set_option autoImplicit false
namespace Walks
open Finset

/-- 67 rows, 18 columns, 12 bits per cell. Only the inequalities checked
    below are needed; the data are not assumed optimal. -/
private def cells : ℕ := 1105797200994246243669196130776622033968861928823026123428830084936019834655448577075992117730724600432670900775691113305478251022309172705152368372621316822360991512868993799794995391164700482080526331811847191421260813140130145766555809152840128774189722809147539318103144552280173010201106658512741944986147532231385123648273711535183255653811890202049403563710659688064548010488662571640918900893254476850353128762276318237747280315377244246173018468576580332076070652721258497449764232811730520574123689680710964602441230459761067659526879117289582878248787653206364568005151901350294519613437150171441900490419340500474280690539019196638684548260207346331066584687615083137847176338209489301149574117429738412889728602337485886785387263740504880357054283825674478119788406070948530951450153535009307845230061992210006025746964365435338068608846589269530967197969578620274177976228908281951083075839139256988893425099119375159239871821151589077798792154262985867535341407441151723819444991216021183848370742743682071512656678105566345654119177444109935291204231966530250508815149979709930247583841243946320809876929674623565104110412127449797209615531093391126622445959921917793465660365248706284518120230107862968727325491426996576604111954310950561570613035432980657915084317346947875006956406854516383849549614392667875294904099055426791662375614157758789932352849397886998832243833472816899479185217532652646989359292880986761468343677263978228055251438018252659686541346467764627236664218617369639055680948651785878465897915114743555100715627282843157828481046650624625720303200971353812180513473461715275046108050390366715509005209202880928291859244750387630838017926591394345731088218472091066137050100835252209260510468413052488838583124403551482039371115455853139134406623342443934500011945666403810451531953486071198167935296315734379083888063200003166838549057842180906514926041737016284063667799265093493308263538635813300704933552714554128423539228372784112786524082630670653801303550307465037820083210322421118181109125846259671087129368297916274485268746603928220331274598255346468839476537651967053021580692402872847558322640644675105098616017806881676694591956911483062819177504465678005862147365398331903081711847439279830590070450027764387668457280120502698617663381831947741361511469282034497997574256375227382494380893900633827839731169168916121844748442363761954415951239253772883220454571833801328605409791116892171601622501617626854282097865863861754578790732169163889093129313417428653799475235114467608912218359826213931827284236926775924405894566696510522235808389499216348163807916064259722895037483627835660601712118216151257507215528251310734171984049666201638508803251367357600646148211714201426848733227035295870734057069710548415339456713168386028035005756407147298988332807026756091752683393838171326298595897325583918186922838931372027291611991584252801911975778666447856201247930158069102162449124622451990528395053046070872808636191479720709376924504584894351434338105729617744698416654531001191704093171431983689691618198210929461040188856645025461870518458901309387774966127479024696992500934434133335038735798720933515163875783864208118262628210476653447551885504317352996098951253859108053004775608720217602869147869479780123513586511756500578982949113127522786055005047427552957002760812588454105971428483561495601654572896187374084994766132679365899345118930311036980982128203073615074000324871400506888128944281706727217187015249067318677089828109169443863065074328047357179791412715840275014696412423152852004418243833157811998797889421044273370489720993117861168475214249736436508621433053054533705605917537898099288156895001068035713441754801987084695919931462567676731666818731894647475055434919283717588920462030873806720800374369734726079896742024812124284889512343291809218815724588258073407981479333528920016692257232539877470715132013168936023448401106386045407172449892907340153064274186068313704008305384245368313081688600442868964539377629411689708866741884138684598285684135318818143059304706023021665178887680159266565185950271637523929683405894019295482650943073395345625548491176909529052198058067287598862345694797802949488100303456085471861106457702945606824245475562970373635898890980996440273240059960254612277293604732852703541960023765500072656722134615906295335940523844020146848923648

def R (d t : ℕ) : ℕ := (cells >>> (12 * (18*d+t))) % 4096

def star (d : ℕ) : ℕ :=
  if d < 34 then R d 17 else
    max (R d 16) (272+4*(d-17)+max (R (d-17) 16) (R (d-17) 17 - 60))

theorem control : R 15 11 = 138 ∧ star 33 = 576 ∧ star 34 = 584 := by decide +kernel

/- The table is a supersolution, not an oracle. For a possible actual maximum t,
   either peeling already fits, or the first even number above the bound
   fails the walk inequality with a nonnegative slope from there onward. -/
private def step (d t : ℕ) : Bool :=
  let b := R d t
  let x := b + 2
  decide (R d (t-1) ≤ b ∧ b % 2 = 0 ∧
    (d < t ∨ t*(t-1)+4*(d-t)+R (d-t) t ≤ b ∨
      (d*(4*d*(d-1)+t*x) < x*x+2*d*x ∧ d*t ≤ x+x+2*d)))

private noncomputable def allTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1) && allTo f n

private theorem get {f : ℕ → Bool} {m n : ℕ} (h : allTo f n = true)
    (le : m ≤ n) : f m = true := by
  induction n with
  | zero => have : m = 0 := by omega
            subst m
            exact h
  | succ n ih =>
    rw [allTo, Bool.and_eq_true] at h
    by_cases e : m = n+1
    · rw [e]; exact h.1
    · exact ih h.2 (by omega)

set_option maxHeartbeats 2000000 in
private theorem cert : allTo (fun d => allTo (fun s => step d (s+1)) 16) 66 = true := by
  decide +kernel

private theorem certAt {d t : ℕ} (hd : d ≤ 66) (ht : t ≤ 17) (pos : 0 < t) :
    step d t = true := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  exact get (f := fun s => step d (s+1)) (get (f := fun d => allTo (fun s => step d (s+1)) 16) (n := 66) (m := d) cert hd) (show u ≤ 16 by omega)


/- Once the test fails at x it fails at every x+k. -/
private theorem rejects {d t x k : ℕ}
    (bad : d*(4*d*(d-1)+t*x) < x*x+2*d*x) (slope : d*t ≤ x+x+2*d) :
    d*(4*d*(d-1)+t*(x+k)) < (x+k)*(x+k)+2*d*(x+k) := by
  have hk := Nat.mul_le_mul_right k slope
  rw [add_mul, add_mul] at hk
  rw [mul_add t, ← add_assoc, mul_add d, ← mul_assoc d t k,
      add_mul, mul_add x, mul_add k, mul_comm k x, mul_add (2*d)]
  omega

private theorem numeric {d t z : ℕ} (hd : d ≤ 66) (ht : t ≤ 17) (pos : 0 < t)
    (td : t ≤ d) (ev : z % 2 = 0)
    (rem : z ≤ t*(t-1)+4*(d-t)+R (d-t) t)
    (walk : z*z+2*d*z ≤ d*(4*d*(d-1)+t*z)) : z ≤ R d t := by
  have h := certAt hd ht pos
  unfold step at h
  dsimp only at h
  obtain ⟨_,hb,alt⟩ := of_decide_eq_true h
  rcases alt with h | h | ⟨h₁,h₂⟩
  · omega
  · omega
  · by_contra hn
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show R d t + 2 ≤ z by omega)
    rw [hk] at walk
    exact Nat.not_lt_of_ge walk (rejects h₁ h₂)

private theorem mono {d t : ℕ} (hd : d ≤ 66) (ht : t ≤ 17) (pos : 0 < t) :
    R d (t-1) ≤ R d t := by
  have h := certAt hd ht pos
  unfold step at h
  dsimp only at h
  exact (of_decide_eq_true h).1

variable {α : Type*} [DecidableEq α]
variable {A B : Finset (Finset α)} {X Y Z T U S : Finset α} {t : ℕ}

private def adj (X Y : Finset α) : ℕ := if (X ∩ Y).card = 3 then 1 else 0
private def deg (A : Finset (Finset α)) (X : Finset α) := ∑ Y ∈ A, adj X Y
private def edges (A : Finset (Finset α)) := ∑ X ∈ A, deg A X
private def Cap (A : Finset (Finset α)) (S : Finset α) (t : ℕ) :=
  ∀ T ∈ S.powersetCard 3, (A.filter (T ⊆ ·)).card ≤ t

private theorem sym (X Y : Finset α) : adj X Y = adj Y X := by
  unfold adj
  rw [inter_comm]

private theorem decomposition (P : Finset α → Prop) [DecidablePred P]
    (A : Finset (Finset α)) :
    edges A = edges (A.filter P) + edges (A.filter fun X => ¬ P X) +
      2 * ∑ X ∈ A.filter (fun X => ¬ P X), deg (A.filter P) X := by
  have f : ∀ X, deg A X = deg (A.filter P) X + deg (A.filter fun Y => ¬ P Y) X :=
    fun X => (sum_filter_add_sum_filter_not A P (adj X)).symm
  have cross : (∑ X ∈ A.filter P, deg (A.filter fun Y => ¬ P Y) X) =
      ∑ X ∈ A.filter (fun X => ¬ P X), deg (A.filter P) X := by
    unfold deg
    rw [sum_comm]
    exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => sym Y X
  unfold edges
  rw [← sum_filter_add_sum_filter_not A P (deg A)]
  simp only [f, sum_add_distrib, cross]
  rw [two_mul]
  ac_rfl

private theorem even (size : ∀ X ∈ A, X.card = 4) : edges A % 2 = 0 := by
  induction A using Finset.induction_on with
  | empty => simp [edges]
  | @insert X A hx ih =>
    have e := decomposition (fun Y => Y = X) (insert X A)
    have yes : (insert X A).filter (fun Y => Y = X) = {X} := by
      ext Y
      simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨And.right, fun h => ⟨Or.inl h, h⟩⟩
    have no : (insert X A).filter (fun Y => ¬ Y = X) = A := by
      ext Y
      simp only [mem_filter, mem_insert]
      exact ⟨fun h => h.1.resolve_left h.2, fun h =>
        ⟨Or.inr h, fun he => hx (he ▸ h)⟩⟩
    have zero : edges {X} = 0 := by
      simp [edges, deg, adj, size X (mem_insert_self X A)]
    rw [yes,no,zero] at e
    have := ih (fun Y h => size Y (mem_insert_of_mem h))
    omega

/- Two different endpoints with a common neighbor meet in at least two labels.
   When exactly two of the shared labels are kept, the neighbor lies in their union. -/
private theorem commonFacts (hz : Z.card = 4)
    (xz : (X ∩ Z).card = 3) (yz : (Y ∩ Z).card = 3)
    (small : (X ∩ Y ∩ Z).card ≤ 2) :
    (X ∩ Y ∩ Z).card = 2 ∧ (X ∩ Z) ∪ (Y ∩ Z) = Z := by
  have h := card_union_add_card_inter (X ∩ Z) (Y ∩ Z)
  have he : (X ∩ Z) ∩ (Y ∩ Z) = X ∩ Y ∩ Z := by
    ext a
    simp only [mem_inter]
    exact ⟨fun p => ⟨⟨p.1.1,p.2.1⟩,p.1.2⟩,fun p => ⟨⟨p.1.1,p.2⟩,⟨p.1.2,p.2⟩⟩⟩
  rw [he] at h
  have sub : (X ∩ Z) ∪ (Y ∩ Z) ⊆ Z := union_subset inter_subset_right inter_subset_right
  have := card_le_card sub
  exact ⟨by omega, eq_of_subset_of_card_le sub (by omega)⟩

private theorem splitEq (h : X \ Z = X \ U) : X ∩ Z = X ∩ U := by
  ext a
  simp only [mem_inter]
  constructor
  · rintro ⟨ha,hz⟩
    refine ⟨ha,?_⟩
    by_contra hn
    exact (mem_sdiff.mp (show a ∈ X \ Z from h.symm ▸ mem_sdiff.mpr ⟨ha, hn⟩)).2 hz
  · rintro ⟨ha,hu⟩
    refine ⟨ha,?_⟩
    by_contra hn
    exact (mem_sdiff.mp (show a ∈ X \ U from h ▸ mem_sdiff.mpr ⟨ha, hn⟩)).2 hu

private theorem two (hx : X.card = 4) (hy : Y.card = 4)
    (k : (X ∩ Y).card ≤ 2) (size : ∀ Z ∈ B, Z.card = 4)
    (common : ∀ Z ∈ B, (X ∩ Z).card = 3 ∧ (Y ∩ Z).card = 3) : B.card ≤ 4 := by
  have facts (Z) (hZ : Z ∈ B) :
      (X ∩ Y).card = 2 ∧ X ∩ Y ⊆ Z ∧ (X ∩ Z) ∪ (Y ∩ Z) = Z := by
    have sub : (X ∩ Y) ∩ Z ⊆ X ∩ Y := inter_subset_left
    have h := card_le_card sub
    obtain ⟨c,u⟩ := commonFacts (size Z hZ) (common Z hZ).1 (common Z hZ).2 (by omega)
    have e := eq_of_subset_of_card_le sub (by omega)
    exact ⟨by omega, inter_eq_left.mp e,u⟩
  by_cases he : B = ∅
  · simp [he]
  obtain ⟨V,hV⟩ := nonempty_iff_ne_empty.mpr he
  have xy := card_sdiff_add_card_inter X Y
  have yx := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at yx
  have k2 := (facts V hV).1
  let D := (X \ Y).powersetCard 1 ×ˢ (Y \ X).powersetCard 1
  have dc : D.card = 4 := by
    unfold D
    rw [card_product,card_powersetCard,card_powersetCard,
      show (X \ Y).card = 2 by omega, show (Y \ X).card = 2 by omega]
    decide
  rw [← dc]
  refine card_le_card_of_injOn (fun Z => (X \ Z, Y \ Z)) ?_ ?_
  · intro Z hZ
    obtain ⟨a,b⟩ := common Z hZ
    have c := (facts Z hZ).2.1
    have xz := card_sdiff_add_card_inter X Z
    have yz := card_sdiff_add_card_inter Y Z
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨fun i hi =>
      let p := mem_sdiff.mp hi
      mem_sdiff.mpr ⟨p.1,fun iy => p.2 (c (mem_inter.mpr ⟨p.1,iy⟩))⟩, by change (X \ Z).card = 1; omega⟩,
      mem_powersetCard.mpr ⟨fun i hi =>
      let p := mem_sdiff.mp hi
      mem_sdiff.mpr ⟨p.1,fun ix => p.2 (c (mem_inter.mpr ⟨ix,p.1⟩))⟩, by change (Y \ Z).card = 1; omega⟩⟩
  · intro Z hZ U hU e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact (facts Z hZ).2.2.symm.trans
      ((congrArg₂ (· ∪ ·) (splitEq a) (splitEq b)).trans (facts U hU).2.2)

private theorem three (hx : X.card = 4) (hy : Y.card = 4)
    (k : (X ∩ Y).card = 3) (size : ∀ Z ∈ B, Z.card = 4)
    (common : ∀ Z ∈ B, (X ∩ Z).card = 3 ∧ (Y ∩ Z).card = 3 ∧ ¬ X ∩ Y ⊆ Z) :
    B.card ≤ 3 := by
  have facts (Z) (hZ : Z ∈ B) :
      ((X ∩ Y) \ Z).card = 1 ∧ (X ∩ Y) \ Z = X \ Z ∧
      (X ∩ Y) \ Z = Y \ Z ∧ (X ∩ Z) ∪ (Y ∩ Z) = Z := by
    obtain ⟨a,b,c⟩ := common Z hZ
    have low : (X ∩ Y ∩ Z).card ≤ 2 := by
      by_contra hn
      exact c (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega)))
    obtain ⟨cc,u⟩ := commonFacts (size Z hZ) a b low
    have h := card_sdiff_add_card_inter (X ∩ Y) Z
    have xz := card_sdiff_add_card_inter X Z
    have yz := card_sdiff_add_card_inter Y Z
    have sx : (X ∩ Y) \ Z ⊆ X \ Z := sdiff_subset_sdiff inter_subset_left (Subset.refl _)
    have sy : (X ∩ Y) \ Z ⊆ Y \ Z := sdiff_subset_sdiff inter_subset_right (Subset.refl _)
    exact ⟨by omega,eq_of_subset_of_card_le sx (by omega),eq_of_subset_of_card_le sy (by omega),u⟩
  have dc : ((X ∩ Y).powersetCard 1).card = 3 := by
    rw [card_powersetCard,k]
    decide
  rw [← dc]
  refine card_le_card_of_injOn (fun Z => (X ∩ Y) \ Z) ?_ ?_
  · intro Z hZ
    exact mem_powersetCard.mpr ⟨sdiff_subset, (facts Z hZ).1⟩
  · intro Z hZ U hU e
    obtain ⟨_,a,b,c⟩ := facts Z hZ
    obtain ⟨_,p,q,r⟩ := facts U hU
    exact c.symm.trans ((congrArg₂ (· ∪ ·) (splitEq (a.symm.trans (e.trans p)))
      (splitEq (b.symm.trans (e.trans q)))).trans r)

/- Separate the common neighbors that contain the full triple from the others.
   X and Y themselves occupy two places on the triple. -/
private def middle (A : Finset (Finset α)) (X Y : Finset α) :=
  A.filter fun Z => (X ∩ Z).card = 3 ∧ (Y ∩ Z).card = 3

private theorem adjCommon (fit : ∀ X ∈ A, X ⊆ S) (size : ∀ X ∈ A, X.card = 4)
    (cap : Cap A S t) (hx : X ∈ A) (hy : Y ∈ A) (k : (X ∩ Y).card = 3) :
    (middle A X Y).card ≤ t+1 := by
  let T := X ∩ Y
  let B := middle A X Y
  let D := B.filter (T ⊆ ·)
  have lo : (B.filter (fun Z => ¬ T ⊆ Z)).card ≤ 3 := by
    apply three (size X hx) (size Y hy) k
    · intro Z hZ
      exact size Z (mem_filter.mp (mem_filter.mp hZ).1).1
    · intro Z hZ
      obtain ⟨a,b⟩ := mem_filter.mp hZ
      exact ⟨(mem_filter.mp a).2.1,(mem_filter.mp a).2.2,b⟩
  have hi : D.card + 2 ≤ t := by
    have ne : X ≠ Y := by
      rintro rfl
      rw [inter_self, size X hx] at k
      contradiction
    have nx : X ∉ D := by
      intro h
      have p := (mem_filter.mp (mem_filter.mp h).1).2.1
      rw [inter_self,size X hx] at p
      contradiction
    have ny : Y ∉ D := by
      intro h
      have p := (mem_filter.mp (mem_filter.mp h).1).2.2
      rw [inter_self,size Y hy] at p
      contradiction
    have sub : insert X (insert Y D) ⊆ A.filter (T ⊆ ·) := by
      intro Z h
      rcases mem_insert.mp h with rfl | h
      · exact mem_filter.mpr ⟨hx,inter_subset_left⟩
      rcases mem_insert.mp h with rfl | h
      · exact mem_filter.mpr ⟨hy,inter_subset_right⟩
      obtain ⟨p,q⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp p).1,q⟩
    have h := (card_le_card sub).trans (cap T (mem_powersetCard.mpr
      ⟨Finset.Subset.trans inter_subset_left (fit X hx),k⟩))
    rw [card_insert_of_notMem (by simp [ne,nx]),card_insert_of_notMem ny] at h
    exact h
  have h : D.card + (B.filter (fun Z => ¬ T ⊆ Z)).card = (middle A X Y).card :=
    card_filter_add_card_filter_not (s := B) (T ⊆ ·)
  omega

private theorem point (fit : ∀ X ∈ A, X ⊆ S) (size : ∀ X ∈ A, X.card = 4)
    (cap : Cap A S t) (hx : X ∈ A) (hy : Y ∈ A) :
    (∑ Z ∈ A, adj X Z * adj Y Z) + 3*adj X Y + (if X = Y then 4 else 0) ≤
    4 + t*adj X Y + (if X = Y then deg A X else 0) := by
  by_cases eq : X = Y
  · subst Y
    have same : (∑ Z ∈ A, adj X Z * adj X Z) = deg A X := by
      apply sum_congr rfl
      intro Z _
      unfold adj
      split <;> decide
    rw [same]
    simp [adj,size X hx,add_comm]
  have e : (∑ Z ∈ A, adj X Z * adj Y Z) = (middle A X Y).card := by
    unfold middle
    have h := sum_boole (R := ℕ) (fun Z => (X ∩ Z).card = 3 ∧ (Y ∩ Z).card = 3) A
    rw [Nat.cast_id] at h
    rw [← h]
    apply sum_congr rfl
    intro Z _
    unfold adj
    by_cases a : (X ∩ Z).card = 3 <;> by_cases b : (Y ∩ Z).card = 3 <;> simp [a,b]
  rw [e, ite_eq_right eq, ite_eq_right eq]
  unfold adj
  by_cases k : (X ∩ Y).card = 3
  · rw [ite_eq_left k,mul_one,mul_one]
    have := adjCommon fit size cap hx hy k
    omega
  rw [ite_eq_right k,mul_zero,mul_zero]
  have small : (X ∩ Y).card ≤ 2 := by
    by_contra hn
    have x := size X hx
    have y := size Y hy
    exact eq ((eq_of_subset_of_card_le (inter_subset_left : X ∩ Y ⊆ X) (by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  have c : (middle A X Y).card ≤ 4 := two (size X hx) (size Y hy) small
    (fun Z h => size Z (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  omega

private theorem twice (a b : ℕ) : a*b + a*b ≤ a*a + b*b := by
  have f (x y : ℕ) (h : x ≤ y) : x*y + x*y ≤ x*x + y*y := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_mul, mul_add, mul_add k, mul_comm k x]
    omega
  rcases Nat.le_total a b with h|h
  · exact f a b h
  rw [mul_comm a b,add_comm (a*a)]
  exact f b a h

private theorem cauchy {β : Type*} (B : Finset β) (f : β → ℕ) :
    (∑ i ∈ B, f i) * (∑ i ∈ B, f i) ≤ B.card * ∑ i ∈ B, f i * f i := by
  have h := sum_le_sum (s := B) (fun i _ => sum_le_sum (s := B) (fun j _ => twice (f i) (f j)))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at h
  simp only [← mul_sum, ← sum_mul] at h
  omega

/- Read each ordered walk once by its endpoints and once by its middle member. -/
private theorem central (A : Finset (Finset α)) :
    (∑ X ∈ A, ∑ Y ∈ A, ∑ Z ∈ A, adj X Z * adj Y Z) =
      ∑ Z ∈ A, deg A Z * deg A Z := by
  have f (X : Finset α) : (∑ Y ∈ A, ∑ Z ∈ A, adj X Z * adj Y Z) =
      ∑ Z ∈ A, adj Z X * deg A Z := by
    rw [sum_comm]
    apply sum_congr rfl
    intro Z _
    rw [← mul_sum,sym X Z]
    exact congrArg (_ * ·) (sum_congr rfl fun Y _ => sym Y Z)
  simp only [f]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (sum_mul _ _ _).symm

private theorem row (fit : ∀ X ∈ A, X ⊆ S) (size : ∀ X ∈ A, X.card = 4)
    (cap : Cap A S t) (hx : X ∈ A) :
    (∑ Y ∈ A, ∑ Z ∈ A, adj X Z * adj Y Z) + 3*deg A X + 4 ≤
    4*A.card + t*deg A X + deg A X := by
  have h := sum_le_sum (s := A) fun Y hy => point fit size cap hx hy
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at h
  simp only [← mul_sum, sum_ite_eq, ite_eq_left hx] at h
  rw [mul_comm 4 A.card]
  exact h

private theorem walk (fit : ∀ X ∈ A, X ⊆ S) (size : ∀ X ∈ A, X.card = 4)
    (cap : Cap A S t) :
    edges A * edges A + 2*A.card*edges A ≤ A.card*(4*A.card*(A.card-1)+t*edges A) := by
  have h := sum_le_sum (s := A) fun X hx => row fit size cap hx
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at h
  simp only [← mul_sum, central] at h
  rw [mul_comm A.card (4*A.card),mul_comm A.card 4] at h
  have b : (∑ Z ∈ A, deg A Z * deg A Z) + 2*edges A ≤
      4*A.card*(A.card-1)+t*edges A := by
    rw [Nat.mul_sub,mul_one]
    unfold edges
    omega
  have prod := Nat.mul_le_mul_left A.card b
  rw [mul_add A.card, ← mul_assoc A.card 2, mul_comm A.card 2] at prod
  have c := cauchy A (deg A)
  unfold edges at *
  omega

/- An extension of a triple is determined by its single new label (the tip). -/
private theorem tip (ht : T.card = 3) (hx : X.card = 4) (inc : T ⊆ X) :
    (X \ T).card = 1 := by rw [card_sdiff_of_subset inc,hx,ht]

private theorem tip_inj (a : T ⊆ X) (b : T ⊆ Y) (e : X \ T = Y \ T) : X = Y := by
  exact (sdiff_union_of_subset a).symm.trans
    ((congrArg (· ∪ T) e).trans (sdiff_union_of_subset b))

private theorem tipCount (ht : T.card = 3) (size : ∀ X ∈ B, X.card = 4)
    (inc : ∀ X ∈ B, T ⊆ X) (all : ∀ X ∈ B, X \ T ⊆ U) :
    B.card ≤ U.card := by
  have eq : (U.powersetCard 1).card = U.card := by rw [card_powersetCard,Nat.choose_one_right]
  rw [← eq]
  refine card_le_card_of_injOn (· \ T) ?_ ?_
  · intro X hX
    exact mem_powersetCard.mpr ⟨all X hX,tip ht (size X hX) (inc X hX)⟩
  · intro X hX Y hY e
    exact tip_inj (inc X hX) (inc Y hY) e

private theorem many (ht : T.card = 3) (size : ∀ X ∈ B, X.card = 4)
    (inc : ∀ X ∈ B, T ⊆ X) {k : ℕ} (small : (U ∩ T).card < k)
    (hits : ∀ X ∈ B, k ≤ (U ∩ X).card) :
    B.card ≤ (U \ T).card ∧ (B.Nonempty → k ≤ (U ∩ T).card + 1) := by
  have aux (X) (hX : X ∈ B) : X \ T ⊆ U \ T ∧ k ≤ (U ∩ T).card + 1 := by
    have a : (U ∩ X) \ T ⊆ X \ T := by
      intro i hi
      obtain ⟨p,q⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(mem_inter.mp p).2,q⟩
    have b : U ∩ X ∩ T = U ∩ T := by rw [inter_assoc,inter_eq_right.mpr (inc X hX)]
    have c := card_sdiff_add_card_inter (U ∩ X) T
    rw [b] at c
    have e := tip ht (size X hX) (inc X hX)
    have r := hits X hX
    have eq := eq_of_subset_of_card_le a (by omega)
    rw [eq] at c
    refine ⟨?_, by omega⟩
    rw [← eq]
    intro i hi
    obtain ⟨p,q⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_inter.mp p).1,q⟩
  exact ⟨tipCount ht size inc (fun X hX => (aux X hX).1),
    fun ⟨X,hX⟩ => (aux X hX).2⟩

private theorem crossCount (ht : T.card = 3) (size : ∀ X ∈ A, X.card = 4)
    (hX : X ∈ A) (out : ¬ T ⊆ X) :
    deg (A.filter (T ⊆ ·)) X ≤ 2 ∧
      ((X ∩ T).card < 2 → deg (A.filter (T ⊆ ·)) X = 0) := by
  let B := (A.filter (T ⊆ ·)).filter fun Y => (X ∩ Y).card = 3
  have c : deg (A.filter (T ⊆ ·)) X = B.card := by
    unfold deg adj
    rw [sum_boole,Nat.cast_id]
  have small : (X ∩ T).card < 3 := by
    by_contra hn
    exact out (inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega)))
  have v : B.card ≤ (X \ T).card ∧ (B.Nonempty → 3 ≤ (X ∩ T).card + 1) :=
    many ht (fun Y h => size Y (mem_filter.mp (mem_filter.mp h).1).1)
      (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2) small
      (fun _ h => (mem_filter.mp h).2.ge)
  rw [c]
  have a := card_sdiff_add_card_inter X T
  have b := size X hX
  by_cases e : B.Nonempty
  · have := v.2 e
    omega
  · rw [not_nonempty_iff_eq_empty.mp e,card_empty]
    omega

/- Delete the entire family through one triple; each remaining member costs at most
   four directed cross edges, and members meeting the triple in <2 cost none. -/
private theorem plain (size : ∀ X ∈ A, X.card = 4) : edges A ≤ A.card*(A.card-1) := by
  have f : ∀ X ∈ A, deg A X ≤ A.card - 1 := by
    intro X hX
    have sub : A.filter (fun Y => (X ∩ Y).card = 3) ⊆ A.erase X := by
      intro Y hY
      obtain ⟨hy,k⟩ := mem_filter.mp hY
      refine mem_erase.mpr ⟨?_,hy⟩
      rintro rfl
      rw [inter_self,size _ hy] at k
      contradiction
    unfold deg adj
    rw [sum_boole,Nat.cast_id,← card_erase_of_mem hX]
    exact card_le_card sub
  exact (sum_le_sum f).trans_eq (sum_const_nat (fun _ _ => rfl))

private def rest (A : Finset (Finset α)) (T : Finset α) :=
  A.filter fun X => ¬ T ⊆ X

private theorem peel (ht : T.card = 3) (size : ∀ X ∈ A, X.card = 4)
    (freq : (A.filter (T ⊆ ·)).card = t)
    (sub : B ⊆ rest A T) (low : ∀ X ∈ B, (X ∩ T).card < 2) :
    edges A + 4*B.card ≤ t*(t-1) + 4*(A.card-t) + edges (rest A T) := by
  have h := plain (A := A.filter (T ⊆ ·)) (fun X hx => size X (mem_filter.mp hx).1)
  rw [freq] at h
  have split : t+(rest A T).card = A.card := by
    rw [← freq]; exact card_filter_add_card_filter_not (T ⊆ ·)
  have each (X) (hx : X ∈ rest A T) :
      deg (A.filter (T ⊆ ·)) X + (if X ∈ B then 2 else 0) ≤ 2 := by
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have w := crossCount ht size a b
    split
    · rename_i hX
      rw [w.2 (low X hX)]
    · exact w.1
  have s := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const_nat (fun _ _ => rfl),sum_const_nat (fun _ _ => rfl)] at s
  have e := decomposition (T ⊆ ·) A
  change edges A = edges (A.filter (T ⊆ ·)) + edges (rest A T) +
    2 * ∑ X ∈ rest A T, deg (A.filter (T ⊆ ·)) X at e
  omega

/- Induct on family size plus multiplicity cap. Either lower the cap or peel a
   triple attaining it. The smaller family still satisfies the original cap. -/
private theorem dichotomy (h : Cap A S (t+1)) :
    Cap A S t ∨ ∃ T ∈ S.powersetCard 3, (A.filter (T ⊆ ·)).card = t+1 := by
  by_cases e : ∃ T ∈ S.powersetCard 3, (A.filter (T ⊆ ·)).card = t+1
  · exact Or.inr e
  left
  intro T hT
  exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (h T hT) (fun eq => e ⟨T,hT,eq⟩))

private theorem peeled (size : ∀ X ∈ A, X.card = 4) (ht : T.card = 3)
    (freq : (A.filter (T ⊆ ·)).card = t) :
    edges A ≤ t*(t-1)+4*(A.card-t)+edges (rest A T) := by
  have h := peel (B := ∅) ht size freq (empty_subset _) (fun X h => False.elim (notMem_empty X h))
  simpa only [card_empty,mul_zero,add_zero] using h

private theorem main (fit : ∀ X ∈ A, X ⊆ S) (size : ∀ X ∈ A, X.card = 4)
    (hd : A.card ≤ 66) (ht : t ≤ 17) (cap : Cap A S t) :
    edges A ≤ R A.card t := by
  generalize en : A.card + t = n
  induction n using Nat.strongRecOn generalizing t A with
  | ind n ih =>
    cases t with
    | zero =>
      have e : A = ∅ := by
        by_contra hn
        obtain ⟨X,hX⟩ := nonempty_iff_ne_empty.mpr hn
        have q := size X hX
        obtain ⟨T,h⟩ := powersetCard_nonempty.mpr (show 3 ≤ X.card by omega)
        obtain ⟨sub,hT⟩ := mem_powersetCard.mp h
        have a := cap T (mem_powersetCard.mpr ⟨Finset.Subset.trans sub (fit X hX),hT⟩)
        have b := card_pos.mpr (show (A.filter (T ⊆ ·)).Nonempty from
          ⟨X,mem_filter.mpr ⟨hX,sub⟩⟩)
        omega
      subst A
      simp [edges]
    | succ t =>
      rcases dichotomy cap with less|⟨T,hT,freq⟩
      · have ihval := ih (A.card+t) (by omega) fit size hd (show t ≤ 17 by omega) less rfl
        exact ihval.trans (mono hd ht (Nat.succ_pos _))
      have split : t+1+(rest A T).card = A.card := by
        rw [← freq]; exact card_filter_add_card_filter_not (T ⊆ ·)
      have sub : rest A T ⊆ A := filter_subset _ _
      have new : Cap (rest A T) S (t+1) := by
        intro U hU
        exact (card_le_card (filter_subset_filter _ sub)).trans (cap U hU)
      have ihval := ih ((rest A T).card + (t+1)) (by omega)
        (fun X h => fit X (sub h)) (fun X h => size X (sub h)) (by omega) ht new rfl
      refine numeric hd ht (Nat.succ_pos t) (by omega) (even size) ?_ (walk fit size cap)
      have q := peeled size (mem_powersetCard.mp hT).2 freq
      rw [show (rest A T).card = A.card - (t+1) by omega] at ihval
      exact q.trans (Nat.add_le_add_left ihval _)

private theorem castEdges (A : Finset (Finset α)) :
    (∑ X ∈ A, ∑ Y ∈ A, if (X ∩ Y).card = 3 then (1:ℤ) else 0) = (edges A : ℤ) := by
  simp only [edges, deg, adj, Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero]

theorem bound (S : Finset α) (A : Finset (Finset α)) (t : ℕ)
    (fit : ∀ X ∈ A, X ⊆ S) (size : ∀ X ∈ A, X.card = 4)
    (hd : A.card ≤ 66) (ht : t ≤ 17)
    (cap : ∀ T ∈ S.powersetCard 3, (A.filter (T ⊆ ·)).card ≤ t) :
    (∑ X ∈ A, ∑ Y ∈ A, if (X ∩ Y).card = 3 then (1:ℤ) else 0) ≤ (R A.card t : ℤ) := by
  rw [castEdges]
  have := main fit size hd ht cap
  omega

/- On twenty labels each triple has only seventeen possible tips. A full family
   remaining after deletion therefore cannot omit even one of its possible tips. -/
private theorem full (fit : ∀ X ∈ A, X ⊆ S) (size : ∀ X ∈ A, X.card = 4)
    (hs : S.card = 20) : Cap A S 17 := by
  intro T hT
  obtain ⟨sub,ht⟩ := mem_powersetCard.mp hT
  have c : (A.filter (T ⊆ ·)).card ≤ (S \ T).card := by
    apply tipCount ht
    · exact fun X h => size X (mem_filter.mp h).1
    · exact fun _ h => (mem_filter.mp h).2
    · intro X hX a ha
      obtain ⟨p,q⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨fit X (mem_filter.mp hX).1 p,q⟩
  rwa [card_sdiff_of_subset sub,hs,ht] at c

private theorem overlap (fit : ∀ X ∈ B, X ⊆ S) (size : ∀ X ∈ B, X.card = 4)
    (hs : S.card = 20) (hT : T ∈ S.powersetCard 3) (hU : U ∈ S.powersetCard 3)
    (inc : ∀ X ∈ B, U ⊆ X) (out : ∀ X ∈ B, ¬ T ⊆ X)
    (freq : B.card = 17) : (T ∩ U).card < 2 := by
  obtain ⟨st,ht⟩ := mem_powersetCard.mp hT
  obtain ⟨su,hu⟩ := mem_powersetCard.mp hU
  by_contra hn
  have w := card_sdiff_add_card_inter T U
  have a : ¬ T ⊆ U := by
    obtain ⟨X,hX⟩ := card_pos.mp (show 0 < B.card by omega)
    exact fun sub => out X hX (Finset.Subset.trans sub (inc X hX))
  obtain ⟨i,hi,ni⟩ := not_subset.mp a
  have c : B.card ≤ ((S \ U).erase i).card := by
    apply tipCount hu size inc
    intro X hX j hj
    obtain ⟨p,q⟩ := mem_sdiff.mp hj
    refine mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨fit X hX p,q⟩⟩
    rintro rfl
    apply out X hX
    intro k hk
    by_cases h : k ∈ U
    · exact inc X hX h
    · have e := card_le_one.mp (show (T \ U).card ≤ 1 by omega) k
        (mem_sdiff.mpr ⟨hk,h⟩) j (mem_sdiff.mpr ⟨hi,ni⟩)
      exact e.symm ▸ p
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨st hi,ni⟩),card_sdiff_of_subset su,hs,hu] at c
  omega

private theorem saving (fit : ∀ X ∈ A, X ⊆ S) (size : ∀ X ∈ A, X.card = 4)
    (hs : S.card = 20) (hT : T ∈ S.powersetCard 3) (hU : U ∈ S.powersetCard 3)
    (freq : (A.filter (T ⊆ ·)).card = 17)
    (remaining : ((rest A T).filter (U ⊆ ·)).card = 17) :
    edges A + 60 ≤ 272 + 4*(A.card-17) + edges (rest A T) := by
  let B := (rest A T).filter (U ⊆ ·)
  have sub : B ⊆ rest A T := filter_subset _ _
  have sub' : B ⊆ A := Finset.Subset.trans sub (filter_subset _ _)
  have bs : ∀ X ∈ B, X.card = 4 := fun X h => size X (sub' h)
  have inc : ∀ X ∈ B, U ⊆ X := fun _ h => (mem_filter.mp h).2
  have sm := overlap (fun X h => fit X (sub' h)) bs hs hT hU inc
    (fun _ h => (mem_filter.mp (sub h)).2) remaining
  let D := B.filter fun X => 2 ≤ (T ∩ X).card
  have d : D.card ≤ 2 := by
    have hu := (mem_powersetCard.mp hU).2
    have v : D.card ≤ (T \ U).card ∧ (D.Nonempty → 2 ≤ (T ∩ U).card + 1) :=
      many hu (fun X h => bs X (mem_filter.mp h).1)
        (fun X h => inc X (mem_filter.mp h).1) sm (fun _ h => (mem_filter.mp h).2)
    have e := card_sdiff_add_card_inter T U
    have ht := (mem_powersetCard.mp hT).2
    by_cases h : D.Nonempty
    · have := v.2 h
      omega
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]; decide
  let L := B.filter fun X => ¬ 2 ≤ (T ∩ X).card
  have count : D.card + L.card = 17 := (card_filter_add_card_filter_not
    (s := B) (fun X => 2 ≤ (T ∩ X).card)).trans remaining
  have p := peel (B := L) (mem_powersetCard.mp hT).2 size freq
    (Finset.Subset.trans (filter_subset _ _) sub) (by
      intro X h
      rw [inter_comm]
      exact Nat.lt_of_not_ge (mem_filter.mp h).2)
  omega

/- The saving uses a second full triple in the remainder, not in the original
   family. Two full triples there might lose their common member on deletion. -/
theorem star_bound (S : Finset α) (A : Finset (Finset α))
    (fit : ∀ X ∈ A, X ⊆ S) (size : ∀ X ∈ A, X.card = 4)
    (hd : A.card ≤ 66) (hs : S.card = 20) :
    (∑ X ∈ A, ∑ Y ∈ A, if (X ∩ Y).card = 3 then (1:ℤ) else 0) ≤ (star A.card : ℤ) := by
  rw [castEdges]
  have cap := full fit size hs
  unfold star
  split
  · have := main fit size hd (by decide : 17 ≤ 17) cap
    omega
  rcases dichotomy (t := 16) cap with less|⟨T,hT,freq⟩
  · have := main fit size hd (by decide : 16 ≤ 17) less
    omega
  have split : 17+(rest A T).card = A.card := by
    exact (congrArg (· + (rest A T).card) freq.symm).trans
      (card_filter_add_card_filter_not (s := A) (T ⊆ ·))
  have sub : rest A T ⊆ A := filter_subset _ _
  have ff : ∀ X ∈ rest A T, X ⊆ S := fun X h => fit X (sub h)
  have ss : ∀ X ∈ rest A T, X.card = 4 := fun X h => size X (sub h)
  have restcap := full ff ss hs
  rcases dichotomy (t := 16) restcap with low|⟨U,hU,remaining⟩
  · have p := peeled size (mem_powersetCard.mp hT).2 freq
    have q := main ff ss (by omega) (by decide : 16 ≤ 17) low
    rw [show (rest A T).card = A.card-17 by omega] at q
    omega
  · have p := saving fit size hs hT hU freq remaining
    have q := main ff ss (by omega) (by decide : 17 ≤ 17) restcap
    rw [show (rest A T).card = A.card-17 by omega] at q
    omega

end Walks

namespace Walks
open Finset
variable {α : Type*} [DecidableEq α]
variable {S M X Y T : Finset α} {A : Finset (Finset α)}

/-- Each marked point has a cooccurring marked partner; a three-member
    pair has disjoint remaining pairs. -/
structure SmallMarks (S : Finset α) (A : Finset (Finset α)) (M : Finset α) : Prop where
  sub : M ⊆ S
  fit : ∀ X ∈ A, X ⊆ S
  size : ∀ X ∈ A, X.card = 4
  ground : S.card = 20
  partners : ∀ x ∈ M, ∃ y ∈ M, y ≠ x ∧ A.filter (x ∈ ·) = A.filter (y ∈ ·) ∧
    ((A.filter (x ∈ ·)).card = 2 ∨ ((A.filter (x ∈ ·)).card = 3 ∧
      ∀ X ∈ A.filter (x ∈ ·), ∀ Y ∈ A.filter (x ∈ ·), X ≠ Y → X ∩ Y = {x,y}))

def marked (A : Finset (Finset α)) (M : Finset α) := A.filter fun X => (X ∩ M).Nonempty
def ordinary (A : Finset (Finset α)) (M : Finset α) := A.filter fun X => ¬ (X ∩ M).Nonempty

theorem marked_two (h : SmallMarks S A M) (hx : X ∈ marked A M) : 2 ≤ (X ∩ M).card := by
  obtain ⟨a,ha⟩ := (mem_filter.mp hx).2
  obtain ⟨b,bM,ne,eq,_⟩ := h.partners a (mem_inter.mp ha).2
  have aX := (mem_inter.mp ha).1
  have bX := (mem_filter.mp (show X ∈ A.filter (b ∈ ·) from eq ▸
    mem_filter.mpr ⟨(mem_filter.mp hx).1,aX⟩)).2
  have sub : ({a,b} : Finset α) ⊆ X ∩ M := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ha
    · exact mem_inter.mpr ⟨bX,bM⟩
  have p := card_le_card sub
  rw [card_insert_of_notMem (by simpa using Ne.symm ne),card_singleton] at p
  exact p

theorem marked_split (h : SmallMarks S A M) (hx : X ∈ marked A M)
    (hy : Y ∈ ordinary A M) : (X ∩ Y).card ≤ 2 := by
  have e : (Y ∩ M) = ∅ := not_nonempty_iff_eq_empty.mp (mem_filter.mp hy).2
  have sub : X ∩ Y ⊆ X \ M := by
    intro a ha
    refine mem_sdiff.mpr ⟨(mem_inter.mp ha).1,?_⟩
    intro am
    exact notMem_empty a (e ▸ mem_inter.mpr ⟨(mem_inter.mp ha).2,am⟩)
  have p := card_le_card sub
  have q := card_sdiff_add_card_inter X M
  have r := marked_two h hx
  have s := h.size X (mem_filter.mp hx).1
  omega

theorem marked_neighbors (h : SmallMarks S A M) (hx : X ∈ marked A M) : deg A X ≤ 1 := by
  obtain ⟨a,ha⟩ := (mem_filter.mp hx).2
  obtain ⟨b,bM,ne,eq,pattern⟩ := h.partners a (mem_inter.mp ha).2
  have aX := (mem_inter.mp ha).1
  let F := A.filter (a ∈ ·)
  let B := A.filter fun Y => (X ∩ Y).card = 3
  have fX : X ∈ F := mem_filter.mpr ⟨(mem_filter.mp hx).1,aX⟩
  have bX := (mem_filter.mp (show X ∈ A.filter (b ∈ ·) from eq ▸ fX)).2
  have sub : B ⊆ F.erase X := by
    intro Y hY
    obtain ⟨y,k⟩ := mem_filter.mp hY
    have yna : Y ≠ X := by
      rintro rfl
      rw [inter_self,h.size _ y] at k
      contradiction
    refine mem_erase.mpr ⟨yna,mem_filter.mpr ⟨y,?_⟩⟩
    by_contra hn
    have nb : b ∉ Y := fun hb => hn (mem_filter.mp (show Y ∈ A.filter (a ∈ ·) from eq.symm ▸ mem_filter.mpr ⟨y,hb⟩)).2
    have s : X ∩ Y ⊆ X \ {a,b} := by
      intro z hz
      refine mem_sdiff.mpr ⟨(mem_inter.mp hz).1,?_⟩
      intro zb
      simp only [mem_insert,mem_singleton] at zb
      rcases zb with rfl|rfl
      · exact hn (mem_inter.mp hz).2
      · exact nb (mem_inter.mp hz).2
    have q := card_le_card s
    have sub2 : ({a,b} : Finset α) ⊆ X := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact aX
      · exact bX
    rw [card_sdiff_of_subset sub2, h.size X (mem_filter.mp hx).1,
      card_insert_of_notMem (by simpa using Ne.symm ne),card_singleton,k] at q
    omega
  have z : deg A X = B.card := by unfold deg adj B; rw [sum_boole,Nat.cast_id]
  rw [z]
  rcases pattern with two|⟨three,disj⟩
  · have p := card_le_card sub
    rw [card_erase_of_mem fX] at p
    change F.card = 2 at two
    omega
  have empty : B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro Y hy
    obtain ⟨diff,fy⟩ := mem_erase.mp (sub hy)
    have a := disj X fX Y fy (Ne.symm diff)
    have k := (mem_filter.mp hy).2
    rw [a,card_insert_of_notMem (by simpa using Ne.symm ne),card_singleton] at k
    contradiction
  rw [empty,card_empty]
  decide

theorem cap_small (h : SmallMarks S A M) (neM : M.Nonempty) : Cap A S 15 := by
  obtain ⟨a,am⟩ := neM
  obtain ⟨b,bm,ne,eq,pat⟩ := h.partners a am
  have c : (A.filter (a ∈ ·)).card ≤ 3 := by rcases pat with p|⟨p,_⟩ <;> omega
  intro T hT
  obtain ⟨ts,tc⟩ := mem_powersetCard.mp hT
  let B := A.filter (T ⊆ ·)
  by_cases ha : a ∈ T
  · have sub : B ⊆ A.filter (a ∈ ·) := fun X hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 ha⟩
    have p := card_le_card sub
    change B.card ≤ 15
    omega
  by_cases hb : b ∈ T
  · have sub : B ⊆ A.filter (b ∈ ·) := fun X hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 hb⟩
    rw [← eq] at sub
    have p := card_le_card sub
    change B.card ≤ 15
    omega
  have sub : B.card ≤ (((S \ T).erase a).erase b).card := by
    apply tipCount tc
    · exact fun X hx => h.size X (mem_filter.mp hx).1
    · exact fun X hx => (mem_filter.mp hx).2
    · intro X hx i hi
      obtain ⟨xi,ti⟩ := mem_sdiff.mp hi
      have xA := (mem_filter.mp hx).1
      have p := tip tc (h.size X xA) (mem_filter.mp hx).2
      have noPair (ax : a ∈ X) (bx : b ∈ X) : False := by
        exact ne.symm (card_le_one.mp (by omega : (X \ T).card ≤ 1) a
          (mem_sdiff.mpr ⟨ax,ha⟩) b (mem_sdiff.mpr ⟨bx,hb⟩))
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨h.fit X xA xi,ti⟩⟩⟩
      · rintro rfl
        exact noPair (mem_filter.mp (show X ∈ A.filter (a ∈ ·) from eq.symm ▸ mem_filter.mpr ⟨xA,xi⟩)).2 xi
      · rintro rfl
        exact noPair xi (mem_filter.mp (show X ∈ A.filter (b ∈ ·) from eq ▸ mem_filter.mpr ⟨xA,xi⟩)).2
  have ia := mem_sdiff.mpr ⟨h.sub am,ha⟩
  have ib := mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨h.sub bm,hb⟩⟩
  rw [card_erase_of_mem ib,card_erase_of_mem ia,card_sdiff_of_subset ts,h.ground,tc] at sub
  exact sub

private theorem ordinary_count (A : Finset (Finset α)) (M : Finset α) :
    (ordinary A M).card = A.card - (marked A M).card := by
  have p := card_filter_add_card_filter_not (s := A) (fun X => (X ∩ M).Nonempty)
  change (marked A M).card + (ordinary A M).card = A.card at p
  omega

theorem marked_bound (h : SmallMarks S A M) (hd : A.card ≤ 66) (t : ℕ) (ht : t ≤ 17)
    (cap : ∀ T ∈ S.powersetCard 3, (ordinary A M |>.filter (T ⊆ ·)).card ≤ t) :
    (∑ X ∈ A, ∑ Y ∈ A, if (X ∩ Y).card = 3 then (1:ℤ) else 0) ≤
    (R (A.card-(marked A M).card) t : ℤ) + (marked A M).card := by
  rw [castEdges]
  have e := decomposition (fun X => (X ∩ M).Nonempty) A
  change edges A = edges (marked A M) + edges (ordinary A M) +
    2 * ∑ X ∈ ordinary A M, deg (marked A M) X at e
  have zero : (∑ X ∈ ordinary A M, deg (marked A M) X) = 0 := by
    apply sum_eq_zero
    intro X hx
    apply sum_eq_zero
    intro Y hy
    unfold adj
    rw [inter_comm]
    exact ite_eq_right (by have := marked_split h hy hx; omega)
  rw [zero,mul_zero,add_zero] at e
  have m : edges (marked A M) ≤ (marked A M).card := by
    have p : ∀ X ∈ marked A M, deg (marked A M) X ≤ 1 := by
      intro X hx
      have sub : (marked A M).filter (fun Y => (X ∩ Y).card = 3) ⊆ A.filter (fun Y => (X ∩ Y).card = 3) :=
        filter_subset_filter _ (filter_subset _ _)
      have a := marked_neighbors h hx
      unfold deg adj at a ⊢
      rw [sum_boole,Nat.cast_id] at a ⊢
      exact (card_le_card sub).trans a
    exact (sum_le_sum p).trans_eq (by simp)
  have r := main (A := ordinary A M) (fun X hx => h.fit X (mem_filter.mp hx).1)
    (fun X hx => h.size X (mem_filter.mp hx).1)
    (by have := ordinary_count A M; omega) ht cap
  rw [ordinary_count] at r
  omega

theorem marked_label_bound (h : SmallMarks S A M) (he : 6 ≤ A.card - (marked A M).card) : M.card ≤ 14 := by
  have ff : ordinary A M ⊆ (S \ M).powersetCard 4 := by
    intro X hx
    obtain ⟨xa,e⟩ := mem_filter.mp hx
    exact mem_powersetCard.mpr ⟨fun a ax => mem_sdiff.mpr ⟨h.fit X xa ax,fun am =>
      e ⟨a,mem_inter.mpr ⟨ax,am⟩⟩⟩,h.size X xa⟩
  have c := card_le_card ff
  have sd : (S \ M).card = 20 - M.card := by rw [card_sdiff_of_subset h.sub,h.ground]
  rw [ordinary_count,card_powersetCard,sd] at c
  by_contra hn
  have k : 20-M.card ≤ 5 := by omega
  have v : (20-M.card).choose 4 ≤ 5 := by
    have a := Nat.choose_le_choose 4 k
    exact a.trans (by decide)
  omega

theorem marked_bound15 (h : SmallMarks S A M) (ne : M.Nonempty) (hd : A.card ≤ 66) :
    (∑ X ∈ A, ∑ Y ∈ A, if (X ∩ Y).card = 3 then (1:ℤ) else 0) ≤
    (R (A.card-(marked A M).card) 15 : ℤ) + (marked A M).card := by
  apply marked_bound h hd 15 (by decide)
  intro T hT
  exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (cap_small h ne T hT)

def bad (X Y : Finset α) : ℕ := if (X ∩ Y).card ≤ 1 then 1 else 0

theorem marked_bad (h : SmallMarks S A M) :
    (ordinary A M).card * ((∑ X ∈ marked A M, (X ∩ M).card) - 2*(marked A M).card) ≤
      ∑ X ∈ A, ∑ Y ∈ A, bad X Y := by
  let D := marked A M
  let E := ordinary A M
  have point : ∀ X ∈ D, ∀ Y ∈ E, (X ∩ M).card ≤ 2+2*bad X Y := by
    intro X hx Y hy
    have a := h.size X (mem_filter.mp hx).1
    have b := card_le_card (inter_subset_left : X ∩ M ⊆ X)
    unfold bad
    split
    · omega
    rename_i hn
    have mt : X ∩ Y ⊆ X \ M := by
      intro z hz
      refine mem_sdiff.mpr ⟨(mem_inter.mp hz).1,?_⟩
      intro zm
      exact (mem_filter.mp hy).2 ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).2,zm⟩⟩
    have p := card_le_card mt
    have q := card_sdiff_add_card_inter X M
    omega
  have row : ∀ X ∈ D, E.card*(X ∩ M).card ≤ E.card*2 + 2*∑ Y ∈ E, bad X Y := by
    intro X hx
    have p := sum_le_sum (s := E) (fun Y hy => point X hx Y hy)
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,← mul_sum] using p
  have b := sum_le_sum row
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm D.card] at b
  have ds : D ⊆ A := filter_subset _ _
  have es : E ⊆ A := filter_subset _ _
  have cross : (∑ X ∈ E, ∑ Y ∈ D, bad X Y) = ∑ X ∈ D, ∑ Y ∈ E, bad X Y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro X _
    apply sum_congr rfl
    intro Y _
    unfold bad
    rw [inter_comm]
  have p : 2*(∑ X ∈ D, ∑ Y ∈ E, bad X Y) ≤ ∑ X ∈ A, ∑ Y ∈ A, bad X Y := by
    rw [← sum_filter_add_sum_filter_not A (fun X => (X ∩ M).Nonempty) (fun X => ∑ Y ∈ A, bad X Y)]
    have u : ∀ X, ∑ Y ∈ D, bad X Y ≤ ∑ Y ∈ A, bad X Y := fun X =>
      sum_le_sum_of_subset_of_nonneg ds (fun _ _ _ => Nat.zero_le _)
    have v : ∀ X, ∑ Y ∈ E, bad X Y ≤ ∑ Y ∈ A, bad X Y := fun X =>
      sum_le_sum_of_subset_of_nonneg es (fun _ _ _ => Nat.zero_le _)
    have r := sum_le_sum (s := D) (fun X _ => v X)
    have s := sum_le_sum (s := E) (fun X _ => u X)
    rw [cross] at s
    change _ ≤ (∑ X ∈ D, ∑ Y ∈ A, bad X Y) + ∑ X ∈ E, ∑ Y ∈ A, bad X Y
    omega
  rw [Nat.mul_sub]
  change E.card * (∑ X ∈ D, (X ∩ M).card) - E.card * (2*D.card) ≤ _
  omega

theorem disjoint_pair_bad (h : SmallMarks S A M) {a b : α} (an : a ≠ b)
    (eq : A.filter (a ∈ ·) = A.filter (b ∈ ·))
    (three : (A.filter (a ∈ ·)).card = 3)
    (disj : ∀ X ∈ A.filter (a ∈ ·), ∀ Y ∈ A.filter (a ∈ ·), X ≠ Y → X ∩ Y = {a,b}) :
    2*(A.card-3) ≤ ∑ X ∈ A, ∑ Y ∈ A, bad X Y := by
  let F := A.filter (a ∈ ·)
  let E := A.filter fun X => a ∉ X
  have every : ∀ U ∈ E, 1 ≤ ∑ X ∈ F, bad U X := by
    intro U hU
    have ua := (mem_filter.mp hU).1
    have na := (mem_filter.mp hU).2
    have nb : b ∉ U := fun hb => na (mem_filter.mp (show U ∈ A.filter (a ∈ ·) from eq.symm ▸
      mem_filter.mpr ⟨ua,hb⟩)).2
    have sum : ∑ X ∈ F, (U ∩ X).card ≤ 4 := by
      have p : (F.sigma (fun X => U ∩ X)).card ≤ U.card := by
        apply card_le_card_of_injOn (fun p => p.2)
        · exact fun ⟨X,z⟩ hz => (mem_inter.mp (mem_sigma.mp hz).2).1
        · rintro ⟨X,z⟩ hx ⟨Y,w⟩ hy e
          dsimp at e
          subst w
          have a := mem_sigma.mp hx
          have bdy := mem_sigma.mp hy
          by_cases ee : X=Y
          · subst Y
            rfl
          have mem : z ∈ X ∩ Y := mem_inter.mpr ⟨(mem_inter.mp a.2).2,(mem_inter.mp bdy.2).2⟩
          rw [disj X a.1 Y bdy.1 ee] at mem
          simp only [mem_insert,mem_singleton] at mem
          rcases mem with rfl|rfl
          · exact (na (mem_inter.mp a.2).1).elim
          · exact (nb (mem_inter.mp a.2).1).elim
      rwa [card_sigma,h.size U ua] at p
    by_contra hn
    have hi : ∀ X ∈ F, 2 ≤ (U ∩ X).card := by
      intro X hx
      by_contra hn'
      have p : bad U X ≤ ∑ X ∈ F, bad U X := single_le_sum
        (fun i _ => Nat.zero_le _) hx
      have e : bad U X = 1 := by unfold bad; exact ite_eq_left (by omega)
      rw [e] at p
      omega
    have p := sum_le_sum hi
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,three] at p
    omega
  have cross : (∑ X ∈ F, ∑ Y ∈ E, bad X Y) = ∑ X ∈ E, ∑ Y ∈ F, bad X Y := by
    rw [sum_comm]
    exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => by unfold bad; rw [inter_comm]
  have fs : F ⊆ A := filter_subset _ _
  have es : E ⊆ A := filter_subset _ _
  have p : 2*(∑ X ∈ E, ∑ Y ∈ F, bad X Y) ≤ ∑ X ∈ A, ∑ Y ∈ A, bad X Y := by
    rw [← sum_filter_add_sum_filter_not A (a ∈ ·) (fun X => ∑ Y ∈ A, bad X Y)]
    have u := sum_le_sum (s := F) (fun X _ =>
      sum_le_sum_of_subset_of_nonneg (f := bad X) es (fun _ _ _ => Nat.zero_le _))
    have v := sum_le_sum (s := E) (fun X _ =>
      sum_le_sum_of_subset_of_nonneg (f := bad X) fs (fun _ _ _ => Nat.zero_le _))
    rw [cross] at u
    change _ ≤ (∑ X ∈ F, ∑ Y ∈ A, bad X Y) + ∑ X ∈ E, ∑ Y ∈ A, bad X Y
    omega
  have q := sum_le_sum every
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at q
  have e := card_filter_add_card_filter_not (s := A) (a ∈ ·)
  change F.card + E.card = A.card at e
  change F.card = 3 at three
  omega

end Walks


namespace Walks
open Finset
variable {α : Type*} [DecidableEq α]
variable {S A0 T X : Finset α} {A : Finset (Finset α)}

/-- The deleted triple's members meet a member with at most one triple label
    in two or more points at most three times. -/
theorem shallow_bad (size : ∀ X ∈ A, X.card = 4) (ht : T.card = 3)
    (hx : X ∈ rest A T) (shallow : (X ∩ T).card ≤ 1) :
    2*((A.filter (T ⊆ ·)).card-3) ≤ ∑ U ∈ A, ∑ V ∈ A, bad U V := by
  let F := A.filter (T ⊆ ·)
  let E := rest A T
  let B := F.filter fun Y => 2 ≤ (X ∩ Y).card
  have a : B.card ≤ (X \ T).card ∧ (B.Nonempty → 2 ≤ (X ∩ T).card+1) :=
    many ht (fun Y hy => size Y (mem_filter.mp (mem_filter.mp hy).1).1)
      (fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).2) (by omega)
      (fun _ hy => (mem_filter.mp hy).2)
  have b : B.card ≤ 3 := by
    have q := card_sdiff_add_card_inter X T
    have p := size X (mem_filter.mp hx).1
    by_cases e : B.Nonempty
    · have := a.2 e
      omega
    · rw [not_nonempty_iff_eq_empty.mp e,card_empty]
      decide
  have row : F.card-3 ≤ ∑ Y ∈ F, bad X Y := by
    have eq : (∑ Y ∈ F, bad X Y) = (F.filter fun Y => ¬ 2 ≤ (X ∩ Y).card).card := by
      unfold bad
      have p := sum_boole (R := ℕ) (fun Y => ¬ 2 ≤ (X ∩ Y).card) F
      rw [Nat.cast_id] at p
      rw [← p]
      apply sum_congr rfl
      intro Y _
      by_cases h : 2 ≤ (X ∩ Y).card <;> simp [h,show (X ∩ Y).card ≤ 1 ↔ ¬ 2 ≤ (X ∩ Y).card by omega]
    rw [eq]
    have p := card_filter_add_card_filter_not (s := F) (fun Y => 2 ≤ (X ∩ Y).card)
    change B.card + _ = F.card at p
    omega
  have cross : (∑ U ∈ F, ∑ V ∈ E, bad U V) = ∑ U ∈ E, ∑ V ∈ F, bad U V := by
    rw [sum_comm]
    exact sum_congr rfl fun U _ => sum_congr rfl fun V _ => by unfold bad; rw [inter_comm]
  have fs : F ⊆ A := filter_subset _ _
  have es : E ⊆ A := filter_subset _ _
  have r := row.trans (single_le_sum (fun U _ => Nat.zero_le (∑ V ∈ F, bad U V)) hx)
  have h : 2*(∑ U ∈ E, ∑ V ∈ F, bad U V) ≤ ∑ U ∈ A, ∑ V ∈ A, bad U V := by
    rw [← sum_filter_add_sum_filter_not A (T ⊆ ·) (fun U => ∑ V ∈ A, bad U V)]
    have a := sum_le_sum (s := F) (fun U _ =>
      sum_le_sum_of_subset_of_nonneg (f := bad U) es (fun _ _ _ => Nat.zero_le _))
    have b := sum_le_sum (s := E) (fun U _ =>
      sum_le_sum_of_subset_of_nonneg (f := bad U) fs (fun _ _ _ => Nat.zero_le _))
    rw [cross] at a
    change _ ≤ (∑ U ∈ F, ∑ V ∈ A, bad U V) + ∑ U ∈ E, ∑ V ∈ A, bad U V
    omega
  change F.card - 3 ≤ ∑ U ∈ E, ∑ V ∈ F, bad U V at r
  change 2*(F.card-3) ≤ _
  omega
end Walks

namespace Walks
open Finset
variable {α : Type*} [DecidableEq α]
variable {S T : Finset α} {A : Finset (Finset α)}

private def tips (F : Finset (Finset α)) (T : Finset α) := F.biUnion (· \ T)

private theorem tip_card (ht : T.card = 3) (size : ∀ X ∈ A, X.card = 4)
    (inc : ∀ X ∈ A, T ⊆ X) : (tips A T).card = A.card := by
  unfold tips
  rw [card_biUnion]
  · exact sum_const_nat (fun X hx => tip ht (size X hx) (inc X hx)) |>.trans (Nat.mul_one _)
  · intro X hx Y hy ne
    apply disjoint_left.mpr
    intro x xX xY
    have c := tip ht (size X hx) (inc X hx)
    have d := tip ht (size Y hy) (inc Y hy)
    have eq : X \ T = Y \ T := by
      have ex : ({x}:Finset α) = X \ T := eq_of_subset_of_card_le (singleton_subset_iff.mpr xX) (by simp [c])
      have ey : ({x}:Finset α) = Y \ T := eq_of_subset_of_card_le (singleton_subset_iff.mpr xY) (by simp [d])
      exact ex.symm.trans ey
    exact ne (tip_inj (inc X hx) (inc Y hy) eq)

theorem unseen (ground : S.card = 20) (fit : ∀ X ∈ A, X ⊆ S)
    (size : ∀ X ∈ A, X.card = 4) (cover : ∀ x ∈ S, ∃ X ∈ A, x ∈ X)
    (hT : T ∈ S.powersetCard 3) :
    let F := A.filter (T ⊆ ·)
    let E := rest A T
    let U := S \ (T ∪ tips F T)
    U.card = 17-F.card ∧ U ⊆ E.biUnion (· \ T) := by
  dsimp
  let F := A.filter (T ⊆ ·)
  have st : T ⊆ S := (mem_powersetCard.mp hT).1
  have tc := (mem_powersetCard.mp hT).2
  have ti : tips F T ⊆ S := by
    intro x hx
    obtain ⟨Y,hy,p⟩ := mem_biUnion.mp hx
    exact fit Y (mem_filter.mp hy).1 (mem_sdiff.mp p).1
  have dis : Disjoint T (tips F T) := by
    apply disjoint_left.mpr
    intro x tx hx
    obtain ⟨Y,hy,p⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp p).2 tx
  have c := tip_card tc (A := F) (fun X hx => size X (mem_filter.mp hx).1) (fun X hx => (mem_filter.mp hx).2)
  constructor
  · rw [card_sdiff_of_subset (union_subset st ti),card_union_of_disjoint dis,tc,ground,c]
    change 20 - (3+F.card) = 17-F.card
    omega
  · intro x hx
    obtain ⟨xs,not⟩ := mem_sdiff.mp hx
    obtain ⟨Y,hy,hxy⟩ := cover x xs
    have a : x ∉ T := fun q => not (mem_union_left _ q)
    have b : x ∉ tips F T := fun q => not (mem_union_right _ q)
    have n : ¬ T ⊆ Y := fun q => b (mem_biUnion.mpr ⟨Y,mem_filter.mpr ⟨hy,q⟩,mem_sdiff.mpr ⟨hxy,a⟩⟩)
    exact mem_biUnion.mpr ⟨Y,mem_filter.mpr ⟨hy,n⟩,mem_sdiff.mpr ⟨hxy,a⟩⟩
end Walks

namespace Walks
open Finset
variable {α : Type*} [DecidableEq α]
variable {S T : Finset α} {A : Finset (Finset α)}

theorem shallow_or (_ground : S.card = 20) (_fit : ∀ X ∈ A, X ⊆ S)
    (size : ∀ X ∈ A, X.card = 4) (_cover : ∀ x ∈ S, ∃ X ∈ A, x ∈ X)
    (_d : A.card = 15) (hT : T ∈ S.powersetCard 3)
    (freq : (A.filter (T ⊆ ·)).card = 12 ∨ (A.filter (T ⊆ ·)).card = 13) :
    18 ≤ ∑ X ∈ A, ∑ Y ∈ A, bad X Y ∨
    ∀ X ∈ rest A T, (X ∩ T).card = 2 := by
  by_cases e : ∃ X ∈ rest A T, (X ∩ T).card ≤ 1
  · obtain ⟨X,hx,k⟩ := e
    have p := shallow_bad size (mem_powersetCard.mp hT).2 hx k
    exact Or.inl (by rcases freq with h|h <;> omega)
  right
  intro X hx
  have p : (X ∩ T).card < 3 := by
    by_contra hn
    exact (mem_filter.mp hx).2 (inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right
      (by have := (mem_powersetCard.mp hT).2; omega)))
  have q : ¬ (X ∩ T).card ≤ 1 := fun hn => e ⟨X,hx,hn⟩
  omega
end Walks

namespace Walks
open Finset
variable {α : Type*} [DecidableEq α]
variable {S T : Finset α} {A : Finset (Finset α)}

theorem fourteen_bad (ground : S.card = 20) (fit : ∀ X ∈ A, X ⊆ S)
    (size : ∀ X ∈ A, X.card = 4) (cover : ∀ x ∈ S, ∃ X ∈ A, x ∈ X)
    (d : A.card = 15) (hT : T ∈ S.powersetCard 3)
    (freq : (A.filter (T ⊆ ·)).card = 14) :
    28 ≤ ∑ X ∈ A, ∑ Y ∈ A, bad X Y := by
  let F := A.filter (T ⊆ ·)
  let E := rest A T
  let U := S \ (T ∪ tips F T)
  have ec : E.card = 1 := by
    have h := card_filter_add_card_filter_not (s := A) (T ⊆ ·)
    change F.card + E.card = A.card at h
    change F.card = 14 at freq
    omega
  obtain ⟨X,ex⟩ := card_eq_one.mp ec
  have xa : X ∈ A := (mem_filter.mp (show X ∈ E from ex.symm ▸ mem_singleton_self X)).1
  have p := unseen ground fit size cover hT
  change U.card = 17-F.card ∧ U ⊆ E.biUnion (· \ T) at p
  rw [ex] at p
  simp only [singleton_biUnion] at p
  have sub : U ⊆ X := Finset.Subset.trans p.2 sdiff_subset
  have u : U.card = 3 := by change F.card=14 at freq; omega
  have row : ∀ Y ∈ F, bad X Y = 1 := by
    intro Y hy
    have ss : X ∩ Y ⊆ X \ U := by
      intro z hz
      obtain ⟨zx,zy⟩ := mem_inter.mp hz
      refine mem_sdiff.mpr ⟨zx,?_⟩
      intro zu
      have no := (mem_sdiff.mp zu).2
      by_cases zt : z ∈ T
      · exact no (mem_union_left _ zt)
      · exact no (mem_union_right _ (mem_biUnion.mpr ⟨Y,hy,mem_sdiff.mpr ⟨zy,zt⟩⟩))
    have q := card_le_card ss
    rw [card_sdiff_of_subset sub,size X xa,u] at q
    unfold bad
    exact ite_eq_left q
  have sum : (∑ Y ∈ F, bad X Y) = 14 := (sum_const_nat row).trans (by simpa using freq)
  have cross : (∑ X ∈ F, ∑ Y ∈ E, bad X Y) = ∑ X ∈ E, ∑ Y ∈ F, bad X Y := by
    rw [sum_comm]
    exact sum_congr rfl fun U _ => sum_congr rfl fun V _ => by unfold bad; rw [inter_comm]
  have fs : F ⊆ A := filter_subset _ _
  have es : E ⊆ A := filter_subset _ _
  have e : (∑ U ∈ E, ∑ V ∈ F, bad U V) = 14 := by rw [ex,sum_singleton,sum]
  rw [← sum_filter_add_sum_filter_not A (T ⊆ ·) (fun U => ∑ V ∈ A, bad U V)]
  have a := sum_le_sum (s := F) (fun U _ =>
    sum_le_sum_of_subset_of_nonneg (f := bad U) es (fun _ _ _ => Nat.zero_le _))
  have b := sum_le_sum (s := E) (fun U _ =>
    sum_le_sum_of_subset_of_nonneg (f := bad U) fs (fun _ _ _ => Nat.zero_le _))
  rw [cross,e] at a
  rw [e] at b
  change 28 ≤ (∑ U ∈ F, ∑ V ∈ A, bad U V) + ∑ U ∈ E, ∑ V ∈ A, bad U V
  omega
end Walks

namespace Walks
open Finset
variable {α : Type*} [DecidableEq α]
variable {S T X : Finset α} {A : Finset (Finset α)}

private theorem tip_adj (size : ∀ X ∈ A, X.card = 4) (ht : T.card = 3)
    (small : (X ∩ T).card ≤ 2) :
    deg (A.filter (T ⊆ ·)) X ≤ (X ∩ tips (A.filter (T ⊆ ·)) T).card := by
  let F := A.filter (T ⊆ ·)
  let B := F.filter fun Y => (X ∩ Y).card = 3
  have c : deg F X = B.card := by unfold deg adj B; rw [sum_boole,Nat.cast_id]
  rw [c]
  apply tipCount ht (B := B)
  · exact fun Y hy => size Y (mem_filter.mp (mem_filter.mp hy).1).1
  · exact fun Y hy => (mem_filter.mp (mem_filter.mp hy).1).2
  · intro Y hy
    have yF := (mem_filter.mp hy).1
    have k := (mem_filter.mp hy).2
    have inc := (mem_filter.mp yF).2
    have sc : (Y \ T).card = 1 := tip ht (size Y (mem_filter.mp yF).1) inc
    have s : (X ∩ Y) \ T ⊆ Y \ T := fun i hi =>
      mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hi).1).2,(mem_sdiff.mp hi).2⟩
    have p := card_sdiff_add_card_inter (X ∩ Y) T
    rw [inter_assoc,inter_eq_right.mpr inc] at p
    rw [← eq_of_subset_of_card_le s (by omega)]
    intro i hi
    -- After rewriting, the goal still concerns the same singleton.
    obtain ⟨p,q⟩ := mem_sdiff.mp hi
    exact mem_inter.mpr ⟨(mem_inter.mp p).1,mem_biUnion.mpr ⟨Y,yF,mem_sdiff.mpr ⟨(mem_inter.mp p).2,q⟩⟩⟩

private theorem tip_budget (ground : S.card = 20) (fit : ∀ X ∈ A, X ⊆ S)
    (size : ∀ X ∈ A, X.card = 4) (cover : ∀ x ∈ S, ∃ X ∈ A, x ∈ X)
    (hT : T ∈ S.powersetCard 3) (all : ∀ X ∈ rest A T, (X ∩ T).card = 2) :
    let F := A.filter (T ⊆ ·)
    let E := rest A T
    let U := S \ (T ∪ tips F T)
    (17-F.card) + (∑ X ∈ E, (X ∩ tips F T).card) ≤ 2*E.card ∧
    U ⊆ E.biUnion (fun X => X ∩ U) := by
  dsimp
  let F := A.filter (T ⊆ ·)
  let E := rest A T
  let U := S \ (T ∪ tips F T)
  have p := unseen ground fit size cover hT
  change U.card = 17-F.card ∧ U ⊆ E.biUnion (· \ T) at p
  have su : U ⊆ E.biUnion (fun X => X ∩ U) := by
    intro z hz
    obtain ⟨X,hX,zX⟩ := mem_biUnion.mp (p.2 hz)
    exact mem_biUnion.mpr ⟨X,hX,mem_inter.mpr ⟨(mem_sdiff.mp zX).1,hz⟩⟩
  have unseen_budget := (card_le_card su).trans card_biUnion_le
  rw [p.1] at unseen_budget
  have row (X) (hx : X ∈ E) : (X ∩ U).card + (X ∩ tips F T).card ≤ 2 := by
    have dis : Disjoint (X ∩ U) (X ∩ tips F T) := by
      apply disjoint_left.mpr
      intro z hz he
      exact (mem_sdiff.mp (mem_inter.mp hz).2).2 (mem_union_right _ (mem_inter.mp he).2)
    have sub : (X ∩ U) ∪ (X ∩ tips F T) ⊆ X \ T := by
      intro z hz
      rcases mem_union.mp hz with hz|hz
      · exact mem_sdiff.mpr ⟨(mem_inter.mp hz).1,fun ht =>
          (mem_sdiff.mp (mem_inter.mp hz).2).2 (mem_union_left _ ht)⟩
      · obtain ⟨Y,hy,yz⟩ := mem_biUnion.mp (mem_inter.mp hz).2
        exact mem_sdiff.mpr ⟨(mem_inter.mp hz).1,(mem_sdiff.mp yz).2⟩
    have q := card_le_card sub
    rw [card_union_of_disjoint dis] at q
    have c := card_sdiff_add_card_inter X T
    have t := all X hx
    have s := size X (mem_filter.mp hx).1
    omega
  have ss := sum_le_sum row
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] at ss
  change 17-F.card + (∑ X ∈ E, (X ∩ tips F T).card) ≤ 2*E.card ∧ _
  exact ⟨by omega,su⟩

theorem twelve_edges (ground : S.card = 20) (fit : ∀ X ∈ A, X ⊆ S)
    (size : ∀ X ∈ A, X.card = 4) (cover : ∀ x ∈ S, ∃ X ∈ A, x ∈ X)
    (d : A.card = 15) (hT : T ∈ S.powersetCard 3)
    (freq : (A.filter (T ⊆ ·)).card = 12) :
    18 ≤ ∑ X ∈ A, ∑ Y ∈ A, bad X Y ∨
    (∑ X ∈ A, ∑ Y ∈ A, if (X ∩ Y).card = 3 then (1:ℤ) else 0) ≤ 140 := by
  rcases shallow_or ground fit size cover d hT (Or.inl freq) with a|all
  · exact Or.inl a
  right
  rw [castEdges]
  let F := A.filter (T ⊆ ·)
  let E := rest A T
  have c := card_filter_add_card_filter_not (s := A) (T ⊆ ·)
  change F.card + E.card = A.card at c
  change F.card = 12 at freq
  have e := decomposition (T ⊆ ·) A
  change edges A = edges F + edges E + 2*∑ X ∈ E, deg F X at e
  have h := tip_budget ground fit size cover hT all
  change 17-F.card + (∑ X ∈ E, (X ∩ tips F T).card) ≤ 2*E.card ∧ _ at h
  have cross := sum_le_sum (s := E) fun X hx => tip_adj (X := X) size (mem_powersetCard.mp hT).2 (by have := all X hx; omega)
  change (∑ X ∈ E, deg F X) ≤ ∑ X ∈ E, (X ∩ tips F T).card at cross
  have p := plain (A := F) (fun X hx => size X (mem_filter.mp hx).1)
  have q := plain (A := E) (fun X hx => size X (mem_filter.mp hx).1)
  have ec : E.card = 3 := by omega
  rw [freq] at p
  rw [ec] at q
  omega
end Walks

namespace Walks
open Finset
variable {α : Type*} [DecidableEq α]
variable {S T : Finset α} {A : Finset (Finset α)}

theorem thirteen_edges (ground : S.card = 20) (fit : ∀ X ∈ A, X ⊆ S)
    (size : ∀ X ∈ A, X.card = 4) (cover : ∀ x ∈ S, ∃ X ∈ A, x ∈ X)
    (d : A.card = 15) (hT : T ∈ S.powersetCard 3)
    (freq : (A.filter (T ⊆ ·)).card = 13) :
    18 ≤ ∑ X ∈ A, ∑ Y ∈ A, bad X Y ∨
    (∑ X ∈ A, ∑ Y ∈ A, if (X ∩ Y).card = 3 then (1:ℤ) else 0) ≤ 156 := by
  rcases shallow_or ground fit size cover d hT (Or.inr freq) with a|all
  · exact Or.inl a
  right
  rw [castEdges]
  let F := A.filter (T ⊆ ·)
  let E := rest A T
  let U := S \ (T ∪ tips F T)
  have c := card_filter_add_card_filter_not (s := A) (T ⊆ ·)
  change F.card + E.card = A.card at c
  change F.card = 13 at freq
  have e := decomposition (T ⊆ ·) A
  change edges A = edges F + edges E + 2*∑ X ∈ E, deg F X at e
  have h := tip_budget ground fit size cover hT all
  change 17-F.card + (∑ X ∈ E, (X ∩ tips F T).card) ≤ 2*E.card ∧ U ⊆ E.biUnion (fun X => X ∩ U) at h
  have cross := sum_le_sum (s := E) fun X hx => tip_adj (X := X) size (mem_powersetCard.mp hT).2 (by have := all X hx; omega)
  change (∑ X ∈ E, deg F X) ≤ ∑ X ∈ E, (X ∩ tips F T).card at cross
  have p := plain (A := F) (fun X hx => size X (mem_filter.mp hx).1)
  have ec : E.card = 2 := by omega
  have zero : (∑ X ∈ E, deg F X) = 0 := by omega
  obtain ⟨X,Y,ne,eq⟩ := card_eq_two.mp ec
  have xE : X ∈ E := eq.symm ▸ mem_insert_self _ _
  have yE : Y ∈ E := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have pe := unseen ground fit size cover hT
  change U.card = 17-F.card ∧ _ at pe
  have uc : U.card = 4 := by omega
  have ub : U ⊆ (X ∩ U) ∪ (Y ∩ U) := by
    intro z hz
    obtain ⟨V,hV,hzV⟩ := mem_biUnion.mp (h.2 hz)
    rw [eq] at hV
    simp only [mem_insert,mem_singleton] at hV
    rcases hV with rfl|rfl
    · exact mem_union_left _ hzV
    · exact mem_union_right _ hzV
  have u := card_le_card ub
  have j := card_union_add_card_inter (X ∩ U) (Y ∩ U)
  have le (Z : Finset α) (hz : Z ∈ E) : Z ∩ U ⊆ Z \ T := by
    intro z zz
    refine mem_sdiff.mpr ⟨(mem_inter.mp zz).1,?_⟩
    intro zt
    exact (mem_sdiff.mp (mem_inter.mp zz).2).2 (mem_union_left _ zt)
  have xs := le X xE
  have ys := le Y yE
  have x := card_le_card xs
  have y := card_le_card ys
  have cx := card_sdiff_add_card_inter X T
  have cy := card_sdiff_add_card_inter Y T
  have x2 := all X xE
  have y2 := all Y yE
  have x4 := size X (mem_filter.mp xE).1
  have y4 := size Y (mem_filter.mp yE).1
  have xe := eq_of_subset_of_card_le xs (by omega)
  have ye := eq_of_subset_of_card_le ys (by omega)
  have dis : ((X \ T) ∩ (Y \ T)).card = 0 := by rw [← xe,← ye]; omega
  have sub : (X ∩ Y) \ T ⊆ X \ T ∩ (Y \ T) := by
    intro z hz
    obtain ⟨hz,nt⟩ := mem_sdiff.mp hz
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hz).1,nt⟩,mem_sdiff.mpr ⟨(mem_inter.mp hz).2,nt⟩⟩
  have k := card_le_card sub
  have z := card_sdiff_add_card_inter (X ∩ Y) T
  have w := card_le_card (show X ∩ Y ∩ T ⊆ X ∩ T from fun z hz =>
    mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).1,(mem_inter.mp hz).2⟩)
  have no : adj X Y = 0 := by unfold adj; exact ite_eq_right (by omega)
  have q : edges E = 0 := by
    rw [eq]
    unfold edges deg
    have hn : (Y ∩ X).card ≠ 3 := by rw [inter_comm]; omega
    simp [ne,adj,x4,y4,inter_comm X Y,hn]
  rw [zero,q,mul_zero,add_zero,add_zero] at e
  rw [freq] at p
  omega
end Walks

namespace Walks
open Finset
variable {α : Type*} [DecidableEq α]
variable {S M : Finset α} {A : Finset (Finset α)}

def avoidCount (A : Finset (Finset α)) (a : α) : ℕ :=
  ∑ X ∈ A.filter (a ∈ ·), ∑ Y ∈ A.filter (fun Y => a ∉ Y), bad X Y

theorem avoid_three (h : SmallMarks S A M) {a b : α} (an : a ≠ b)
    (eq : A.filter (a ∈ ·) = A.filter (b ∈ ·))
    (three : (A.filter (a ∈ ·)).card = 3)
    (disj : ∀ X ∈ A.filter (a ∈ ·), ∀ Y ∈ A.filter (a ∈ ·), X ≠ Y → X ∩ Y = {a,b}) :
    A.card-3 ≤ avoidCount A a := by
  let F := A.filter (a ∈ ·)
  let E := A.filter fun X => a ∉ X
  have every : ∀ U ∈ E, 1 ≤ ∑ X ∈ F, bad U X := by
    intro U hU
    have ua := (mem_filter.mp hU).1
    have na := (mem_filter.mp hU).2
    have nb : b ∉ U := fun hb => na (mem_filter.mp (show U ∈ A.filter (a ∈ ·) from eq.symm ▸
      mem_filter.mpr ⟨ua,hb⟩)).2
    have sum : ∑ X ∈ F, (U ∩ X).card ≤ 4 := by
      have p : (F.sigma (fun X => U ∩ X)).card ≤ U.card := by
        apply card_le_card_of_injOn (fun p => p.2)
        · exact fun ⟨X,z⟩ hz => (mem_inter.mp (mem_sigma.mp hz).2).1
        · rintro ⟨X,z⟩ hx ⟨Y,w⟩ hy e
          dsimp at e
          subst w
          have a := mem_sigma.mp hx
          have bdy := mem_sigma.mp hy
          by_cases ee : X=Y
          · subst Y
            rfl
          have mem : z ∈ X ∩ Y := mem_inter.mpr ⟨(mem_inter.mp a.2).2,(mem_inter.mp bdy.2).2⟩
          rw [disj X a.1 Y bdy.1 ee] at mem
          simp only [mem_insert,mem_singleton] at mem
          rcases mem with rfl|rfl
          · exact (na (mem_inter.mp a.2).1).elim
          · exact (nb (mem_inter.mp a.2).1).elim
      rwa [card_sigma,h.size U ua] at p
    by_contra hn
    have hi : ∀ X ∈ F, 2 ≤ (U ∩ X).card := by
      intro X hx
      by_contra hn'
      have p : bad U X ≤ ∑ X ∈ F, bad U X := single_le_sum
        (fun i _ => Nat.zero_le _) hx
      have e : bad U X = 1 := by unfold bad; exact ite_eq_left (by omega)
      rw [e] at p
      omega
    have p := sum_le_sum hi
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,three] at p
    omega
  have q := sum_le_sum every
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at q
  have e := card_filter_add_card_filter_not (s := A) (a ∈ ·)
  change F.card + E.card = A.card at e
  change F.card = 3 at three
  unfold avoidCount
  change _ ≤ ∑ X ∈ F, ∑ Y ∈ E, bad X Y
  rw [sum_comm]
  have symm : (∑ Y ∈ E, ∑ X ∈ F, bad X Y) = ∑ Y ∈ E, ∑ X ∈ F, bad Y X :=
    sum_congr rfl fun Y _ => sum_congr rfl fun X _ => by unfold bad; rw [inter_comm]
  rw [symm]
  omega

theorem avoid_two (h : SmallMarks S A M) {a b : α} (am : a ∈ M) (bm : b ∈ M) (an : a ≠ b)
    (eq : A.filter (a ∈ ·) = A.filter (b ∈ ·))
    (two : (A.filter (a ∈ ·)).card = 2) :
    A.card-17 ≤ avoidCount A a := by
  let F := A.filter (a ∈ ·)
  let E := A.filter fun X => a ∉ X
  let P : Finset α := {a,b}
  have pc : P.card = 2 := card_insert_of_notMem (by simpa using an) |>.trans (by simp)
  have ps : P ⊆ S := by
    intro z hz
    change z ∈ ({a,b} : Finset α) at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact h.sub am
    · exact h.sub bm
  obtain ⟨X,Y,ne,xy⟩ := card_eq_two.mp two
  change F = {X,Y} at xy
  have xF : X ∈ F := xy.symm ▸ mem_insert_self _ _
  have yF : Y ∈ F := xy.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have pf (Z) (hz : Z ∈ F) : P ⊆ Z := by
    have aZ := (mem_filter.mp hz).2
    have bZ := (mem_filter.mp (show Z ∈ A.filter (b ∈ ·) from eq ▸ hz)).2
    intro z zz
    change z ∈ ({a,b} : Finset α) at zz
    simp only [mem_insert,mem_singleton] at zz
    rcases zz with rfl|rfl
    · exact aZ
    · exact bZ
  let D := (X \ P) ∪ (Y \ P)
  have x2 : (X \ P).card = 2 := by rw [card_sdiff_of_subset (pf X xF),h.size X (mem_filter.mp xF).1,pc]
  have y2 : (Y \ P).card = 2 := by rw [card_sdiff_of_subset (pf Y yF),h.size Y (mem_filter.mp yF).1,pc]
  have dge : 3 ≤ D.card := by
    have sx : X \ P ⊆ D := subset_union_left
    have sy : Y \ P ⊆ D := subset_union_right
    have a := card_le_card sx
    have b := card_le_card sy
    by_contra hn
    have r := eq_of_subset_of_card_le sx (by omega)
    have s := eq_of_subset_of_card_le sy (by omega)
    exact ne ((sdiff_union_of_subset (pf X xF)).symm.trans
      ((congrArg (· ∪ P) (r.trans s.symm)).trans (sdiff_union_of_subset (pf Y yF))))
  let Z := E.filter (D ⊆ ·)
  have dz : D ⊆ S \ P := by
    intro z hz
    rcases mem_union.mp hz with p|p
    · exact mem_sdiff.mpr ⟨h.fit X (mem_filter.mp xF).1 (mem_sdiff.mp p).1,(mem_sdiff.mp p).2⟩
    · exact mem_sdiff.mpr ⟨h.fit Y (mem_filter.mp yF).1 (mem_sdiff.mp p).1,(mem_sdiff.mp p).2⟩
  obtain ⟨T,ts⟩ := powersetCard_nonempty.mpr dge
  obtain ⟨td,tc⟩ := mem_powersetCard.mp ts
  have sub : Z.card ≤ ((S \ P) \ T).card := by
    apply tipCount tc
    · exact fun V hv => h.size V (mem_filter.mp (mem_filter.mp hv).1).1
    · exact fun V hv => Finset.Subset.trans td (mem_filter.mp hv).2
    · intro V hv z hz
      have ve := (mem_filter.mp hv).1
      have na := (mem_filter.mp ve).2
      have nb : b ∉ V := fun hb => na (mem_filter.mp (show V ∈ A.filter (a ∈ ·) from eq.symm ▸
        mem_filter.mpr ⟨(mem_filter.mp ve).1,hb⟩)).2
      obtain ⟨vz,nt⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h.fit V (mem_filter.mp ve).1 vz,fun zp => by
        change z ∈ ({a,b} : Finset α) at zp
        simp only [mem_insert,mem_singleton] at zp
        rcases zp with rfl|rfl
        · exact na vz
        · exact nb vz⟩,nt⟩
  rw [card_sdiff_of_subset (Finset.Subset.trans td dz),card_sdiff_of_subset ps,h.ground,pc,tc] at sub
  have row : ∀ V ∈ E, 1 ≤ (∑ W ∈ F, bad V W) + (if D ⊆ V then 1 else 0) := by
    intro V hv
    by_cases k : D ⊆ V
    · rw [ite_eq_left k]; omega
    rw [ite_eq_right k,add_zero]
    by_contra hn
    have zero (W) (hw : W ∈ F) : 2 ≤ (V ∩ W).card := by
      have p := single_le_sum (f := bad V) (fun _ _ => Nat.zero_le _) hw
      by_contra hh
      have e : bad V W = 1 := by unfold bad; exact ite_eq_left (by omega)
      rw [e] at p
      omega
    have na := (mem_filter.mp hv).2
    have nb : b ∉ V := fun hb => na (mem_filter.mp (show V ∈ A.filter (a ∈ ·) from eq.symm ▸
      mem_filter.mpr ⟨(mem_filter.mp hv).1,hb⟩)).2
    have v (W) (hw : W ∈ F) (w2 : (W \ P).card = 2) : W \ P ⊆ V := by
      have s : V ∩ W ⊆ W \ P := by
        intro z hz
        refine mem_sdiff.mpr ⟨(mem_inter.mp hz).2,?_⟩
        intro zp
        change z ∈ ({a,b} : Finset α) at zp
        simp only [mem_insert,mem_singleton] at zp
        rcases zp with rfl|rfl
        · exact na (mem_inter.mp hz).1
        · exact nb (mem_inter.mp hz).1
      have e := eq_of_subset_of_card_le s (by have := zero W hw; omega)
      rw [← e]
      exact inter_subset_left
    exact k (union_subset (v X xF x2) (v Y yF y2))
  have p := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_add_distrib,sum_boole,Nat.cast_id] at p
  change E.card ≤ (∑ V ∈ E, ∑ W ∈ F, bad V W) + Z.card at p
  have count := card_filter_add_card_filter_not (s := A) (a ∈ ·)
  change F.card + E.card = A.card at count
  change F.card = 2 at two
  unfold avoidCount
  change _ ≤ ∑ X ∈ F, ∑ Y ∈ E, bad X Y
  rw [sum_comm]
  have symm : (∑ Y ∈ E, ∑ X ∈ F, bad X Y) = ∑ Y ∈ E, ∑ X ∈ F, bad Y X :=
    sum_congr rfl fun Y _ => sum_congr rfl fun X _ => by unfold bad; rw [inter_comm]
  rw [symm]
  omega

theorem avoid_small (h : SmallMarks S A M) {a : α} (am : a ∈ M) :
    (((A.filter (a ∈ ·)).card = 2 → A.card - 17 ≤ avoidCount A a) ∧
      ((A.filter (a ∈ ·)).card = 3 → A.card - 3 ≤ avoidCount A a)) := by
  obtain ⟨b,bm,ne,eq,pat⟩ := h.partners a am
  constructor
  · exact avoid_two h am bm ne.symm eq
  · intro hc
    rcases pat with h2|⟨h3,dis⟩
    · omega
    exact avoid_three h ne.symm eq h3 dis
end Walks

namespace Walks
open Finset
variable {α : Type*} [DecidableEq α]
variable {S M : Finset α} {A : Finset (Finset α)}

theorem avoidance (h : SmallMarks S A M) {a : α} (am : a ∈ M) :
    let F := A.filter (a ∈ ·)
    (A.card : ℤ) - (if F.card = 2 then 17 else 3) ≤
      ∑ Y ∈ A \ F, ∑ X ∈ F, (bad X Y : ℤ) := by
  dsimp
  let F := A.filter (a ∈ ·)
  let E := A.filter fun Y => a ∉ Y
  have s : A \ F = E := by
    ext Y
    simp only [F,E,mem_sdiff,mem_filter]
    exact ⟨fun h => ⟨h.1,fun ha => h.2 ⟨h.1,ha⟩⟩,fun h => ⟨h.1,fun p => h.2 p.2⟩⟩
  have p := avoid_small h am
  obtain ⟨b,bm,ne,eq,pat⟩ := h.partners a am
  have e : (∑ Y ∈ E, ∑ X ∈ F, (bad X Y : ℤ)) = (avoidCount A a : ℤ) := by
    unfold avoidCount
    rw [Nat.cast_sum,sum_comm]
    simp only [Nat.cast_sum]
    rfl
  change (A.card : ℤ) - (if F.card = 2 then 17 else 3) ≤ ∑ Y ∈ A \ F, ∑ X ∈ F, (bad X Y : ℤ)
  rw [s,e]
  rcases pat with h2|⟨h3,_⟩
  · change F.card = 2 at h2
    rw [ite_eq_left h2]
    have q := p.1 h2
    omega
  · change F.card = 3 at h3
    rw [ite_eq_right (by omega)]
    have q := p.2 h3
    omega
end Walks

namespace Walks
open Finset
variable {α : Type*} [DecidableEq α]
variable {A : Finset (Finset α)} {S : Finset α} {a : α}

private def fiber (A : Finset (Finset α)) (a : α) := A.filter (a ∈ ·)
private def excess (F : Finset (Finset α)) (b : α) : ℤ := max 0 (((fiber F b).card : ℤ)-1)

private theorem excess_pos {F : Finset (Finset α)} {b : α} {X Y : Finset α}
    (hx : X ∈ F) (hy : Y ∈ F) (ne : X ≠ Y) (xb : b ∈ X) (yb : b ∈ Y) :
    1 ≤ excess F b := by
  have sub : ({X,Y}:Finset (Finset α)) ⊆ fiber F b := by
    intro Z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_filter.mpr ⟨hx,xb⟩
    · exact mem_filter.mpr ⟨hy,yb⟩
  have c := card_le_card sub
  rw [card_pair ne] at c
  unfold excess
  omega

private theorem force_pair {F : Finset (Finset α)} {X Y : Finset α}
    (fit : ∀ X ∈ F, X ⊆ S) (atA : ∀ X ∈ F, a ∈ X)
    (hx : X ∈ F) (hy : Y ∈ F) (ne : X ≠ Y)
    (adjXY : (X ∩ Y).card = 3)
    (h : (∑ b ∈ S.erase a, excess F b) ≤ 2) :
    ∃ b c : α, b ≠ c ∧ b ≠ a ∧ c ≠ a ∧
      (∀ z ∈ S.erase a, 1 ≤ excess F z → z = b ∨ z = c) ∧
      fiber F b = {X,Y} ∧ fiber F c = {X,Y} := by
  have ha : a ∈ X ∩ Y := mem_inter.mpr ⟨atA X hx,atA Y hy⟩
  have er : ((X ∩ Y).erase a).card = 2 := by rw [card_erase_of_mem ha,adjXY]
  obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp er
  have bi : b ∈ (X ∩ Y).erase a  := eq.symm ▸ mem_insert_self _ _
  have ci : c ∈ (X ∩ Y).erase a  := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have bb := mem_erase.mp bi
  have cc := mem_erase.mp ci
  have bs : b ∈ S.erase a := mem_erase.mpr ⟨bb.1,fit X hx (mem_inter.mp bb.2).1⟩
  have cs : c ∈ S.erase a := mem_erase.mpr ⟨cc.1,fit X hx (mem_inter.mp cc.2).1⟩
  have eb := excess_pos hx hy ne (mem_inter.mp bb.2).1 (mem_inter.mp bb.2).2
  have ec := excess_pos hx hy ne (mem_inter.mp cc.2).1 (mem_inter.mp cc.2).2
  have sub : ({b,c}:Finset α) ⊆ S.erase a := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact bs
    · exact cs
  have p := sum_le_sum_of_subset_of_nonneg (f := excess F) sub (fun z _ _ => le_max_left _ _)
  rw [sum_insert (by simpa using bc),sum_singleton] at p
  have exactB : excess F b = 1 := by omega
  have exactC : excess F c = 1 := by omega
  refine ⟨b,c,bc,bb.1,cc.1,?_,?_,?_⟩
  · intro z zs ez
    by_contra hn
    have nzb : z ≠ b := fun e => hn (Or.inl e)
    have nzc : z ≠ c := fun e => hn (Or.inr e)
    have ss : insert z ({b,c}:Finset α) ⊆ S.erase a := insert_subset zs sub
    have q := sum_le_sum_of_subset_of_nonneg (f := excess F) ss (fun i _ _ => le_max_left _ _)
    rw [sum_insert (by simp [nzb,nzc]),sum_insert (by simpa using bc),sum_singleton] at q
    omega
  · symm
    apply eq_of_subset_of_card_le
    · intro Z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨hx,(mem_inter.mp bb.2).1⟩
      · exact mem_filter.mpr ⟨hy,(mem_inter.mp bb.2).2⟩
    rw [card_pair ne]
    unfold excess at exactB
    omega
  · symm
    apply eq_of_subset_of_card_le
    · intro Z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨hx,(mem_inter.mp cc.2).1⟩
      · exact mem_filter.mpr ⟨hy,(mem_inter.mp cc.2).2⟩
    rw [card_pair ne]
    unfold excess at exactC
    omega

private theorem adj_in (F : Finset (Finset α)) (a : α) (size : ∀ X ∈ F, X.card = 4)
    (atA : ∀ X ∈ F, a ∈ X) (fit : ∀ X ∈ F, X ⊆ S)
    (spare : (∑ b ∈ S.erase a, excess F b) ≤ 2) :
    (∀ X ∈ F, ∀ Y ∈ F, (X ∩ Y).card ≠ 3) ∨
    ∃ X ∈ F, ∃ Y ∈ F, X ≠ Y ∧ (X ∩ Y).card = 3 ∧
      ∀ U ∈ F, ∀ V ∈ F, (U ∩ V).card = 3 → (U = X ∧ V = Y) ∨ (U = Y ∧ V = X) := by
  by_cases e : ∃ X ∈ F, ∃ Y ∈ F, (X ∩ Y).card = 3
  · obtain ⟨X,hx,Y,hy,k⟩ := e
    have ne : X ≠ Y := by rintro rfl; rw [inter_self,size X hx] at k; contradiction
    obtain ⟨b,c,bc,ba,ca,incl,fb,fc⟩ := force_pair fit atA hx hy ne k spare
    refine Or.inr ⟨X,hx,Y,hy,ne,k,?_⟩
    intro U hu V hv uv
    have une : U ≠ V := by rintro rfl; rw [inter_self,size U hu] at uv; contradiction
    have er : ((U ∩ V).erase a).card = 2 := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨atA U hu,atA V hv⟩),uv]
    have sub : (U ∩ V).erase a ⊆ ({b,c}:Finset α) := by
      intro z hz
      obtain ⟨za,hz⟩ := mem_erase.mp hz
      have ex := excess_pos hu hv une (mem_inter.mp hz).1 (mem_inter.mp hz).2
      have zh := incl z (mem_erase.mpr ⟨za,fit U hu (mem_inter.mp hz).1⟩) ex
      simpa only [mem_insert,mem_singleton] using zh
    have ee := eq_of_subset_of_card_le sub (by rw [card_pair bc,er])
    have bm : b ∈ (U ∩ V).erase a  := ee.symm ▸ mem_insert_self _ _
    have p := (mem_inter.mp (mem_erase.mp bm).2)
    have u : U ∈ ({X,Y}:Finset (Finset α)) := fb ▸ mem_filter.mpr ⟨hu,p.1⟩
    have v : V ∈ ({X,Y}:Finset (Finset α)) := fb ▸ mem_filter.mpr ⟨hv,p.2⟩
    simp only [mem_insert,mem_singleton] at u v
    rcases u with rfl|rfl <;> rcases v with rfl|rfl
    · exact (une rfl).elim
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact (une rfl).elim
  left
  intro X hx Y hy k
  exact e ⟨X,hx,Y,hy,k⟩

private theorem two_hits {U X Y : Finset α} (u4 : U.card = 4) (x4 : X.card = 4)
    (y4 : Y.card = 4) (ua : a ∉ U) (xa : a ∈ X) (ya : a ∈ Y)
    (ne : X ≠ Y) (kx : (U ∩ X).card = 3) (ky : (U ∩ Y).card = 3) :
    (X ∩ Y).card = 3 ∧ U = X.erase a ∪ Y.erase a := by
  have x3 : (X.erase a).card = 3 := by rw [card_erase_of_mem xa,x4]
  have y3 : (Y.erase a).card = 3 := by rw [card_erase_of_mem ya,y4]
  have xx : U ∩ X ⊆ X.erase a := fun z hz =>
    mem_erase.mpr ⟨fun e => ua (e ▸ (mem_inter.mp hz).1),(mem_inter.mp hz).2⟩
  have yy : U ∩ Y ⊆ Y.erase a := fun z hz =>
    mem_erase.mpr ⟨fun e => ua (e ▸ (mem_inter.mp hz).1),(mem_inter.mp hz).2⟩
  have ex := eq_of_subset_of_card_le xx (by omega)
  have ey := eq_of_subset_of_card_le yy (by omega)
  have sx : X.erase a ⊆ U := ex ▸ inter_subset_left
  have sy : Y.erase a ⊆ U := ey ▸ inter_subset_left
  have no : X.erase a ≠ Y.erase a := fun e => ne ((insert_erase xa).symm.trans
    ((congrArg (insert a) e).trans (insert_erase ya)))
  have sub : X.erase a ∪ Y.erase a ⊆ U := union_subset sx sy
  have d := card_le_card sub
  have w : 4 ≤ (X.erase a ∪ Y.erase a).card := by
    by_contra hn
    have p := eq_of_subset_of_card_le (subset_union_left : X.erase a ⊆ X.erase a ∪ Y.erase a) (by omega)
    have q := eq_of_subset_of_card_le (subset_union_right : Y.erase a ⊆ X.erase a ∪ Y.erase a) (by omega)
    exact no (p.trans q.symm)
  have c := card_union_add_card_inter (X.erase a) (Y.erase a)
  have eq := eq_of_subset_of_card_le sub (by omega)
  have er : X.erase a ∩ Y.erase a = (X ∩ Y).erase a := by
    ext z
    simp only [mem_inter,mem_erase]
    exact ⟨fun p => ⟨p.1.1,p.1.2,p.2.2⟩,fun p => ⟨⟨p.1,p.2.1⟩,⟨p.1,p.2.2⟩⟩⟩
  rw [er,card_erase_of_mem (mem_inter.mpr ⟨xa,ya⟩)] at c
  exact ⟨by omega,eq.symm⟩

private theorem edge_none {F : Finset (Finset α)} (h : ∀ X ∈ F, ∀ Y ∈ F, (X ∩ Y).card ≠ 3) :
    edges F = 0 := by
  apply sum_eq_zero
  intro X hx
  apply sum_eq_zero
  intro Y hy
  unfold adj
  exact ite_eq_right (h X hx Y hy)

private theorem edge_pair {F : Finset (Finset α)} {X Y : Finset α}
    (_hx : X ∈ F) (_hy : Y ∈ F) (ne : X ≠ Y)
    (h : ∀ U ∈ F, ∀ V ∈ F, (U ∩ V).card = 3 → (U = X ∧ V = Y) ∨ (U = Y ∧ V = X)) :
    edges F ≤ 2 := by
  have row : ∀ U ∈ F, deg F U ≤ if U = X ∨ U = Y then 1 else 0 := by
    intro U hu
    unfold deg adj
    rw [sum_boole,Nat.cast_id]
    split
    · rename_i hn
      apply card_le_one.mpr
      intro V hv W hw
      have vv := h U hu V (mem_filter.mp hv).1 (mem_filter.mp hv).2
      have ww := h U hu W (mem_filter.mp hw).1 (mem_filter.mp hw).2
      rcases vv with ⟨a,b⟩|⟨a,b⟩ <;> rcases ww with ⟨c,d⟩|⟨c,d⟩
      · exact b.trans d.symm
      · exact (ne (a.symm.trans c)).elim
      · exact (ne (c.symm.trans a)).elim
      · exact b.trans d.symm
    · rename_i hn
      have emp : F.filter (fun V => (U ∩ V).card = 3) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro V hv
        exact hn ((h U hu V (mem_filter.mp hv).1 (mem_filter.mp hv).2).imp And.left And.left)
      rw [emp,card_empty]
  have p := sum_le_sum row
  rw [sum_boole,Nat.cast_id] at p
  have sub : F.filter (fun U => U=X ∨ U=Y) ⊆ ({X,Y}:Finset (Finset α)) := by
    intro U hu
    simpa only [mem_insert,mem_singleton] using (mem_filter.mp hu).2
  exact p.trans ((card_le_card sub).trans_eq (card_pair ne))

private theorem cross_none {F E : Finset (Finset α)} (sizeF : ∀ X ∈ F, X.card = 4)
    (sizeE : ∀ U ∈ E, U.card = 4) (atA : ∀ X ∈ F, a ∈ X) (out : ∀ U ∈ E, a ∉ U)
    (h : ∀ X ∈ F, ∀ Y ∈ F, (X ∩ Y).card ≠ 3) :
    (∑ U ∈ E, deg F U) ≤ E.card := by
  have row : ∀ U ∈ E, deg F U ≤ 1 := by
    intro U hu
    unfold deg adj
    rw [sum_boole,Nat.cast_id]
    apply card_le_one.mpr
    intro X hx Y hy
    by_contra hn
    obtain ⟨xf,kx⟩ := mem_filter.mp hx
    obtain ⟨yf,ky⟩ := mem_filter.mp hy
    exact h X xf Y yf (two_hits (sizeE U hu) (sizeF X xf) (sizeF Y yf) (out U hu)
      (atA X xf) (atA Y yf) hn kx ky).1
  exact (sum_le_sum row).trans_eq (by simp)

private theorem cross_pair {F E : Finset (Finset α)} {X Y : Finset α}
    (sizeF : ∀ X ∈ F, X.card = 4)
    (sizeE : ∀ U ∈ E, U.card = 4) (atA : ∀ X ∈ F, a ∈ X) (out : ∀ U ∈ E, a ∉ U)
    (h : ∀ U ∈ F, ∀ V ∈ F, (U ∩ V).card = 3 → (U = X ∧ V = Y) ∨ (U = Y ∧ V = X)) :
    (∑ U ∈ E, deg F U) ≤ E.card+1 := by
  let W := X.erase a ∪ Y.erase a
  have pair (U) (hu : U ∈ E) {V Z : Finset α}
      (hv : V ∈ F.filter (fun V => (U ∩ V).card = 3))
      (hz : Z ∈ F.filter (fun V => (U ∩ V).card = 3)) (ne : V ≠ Z) :
      U = W ∧ ((V=X ∧ Z=Y) ∨ (V=Y ∧ Z=X)) := by
    obtain ⟨vf,kv⟩ := mem_filter.mp hv
    obtain ⟨zf,kz⟩ := mem_filter.mp hz
    obtain ⟨m,e⟩ := two_hits (sizeE U hu) (sizeF V vf) (sizeF Z zf) (out U hu)
      (atA V vf) (atA Z zf) ne kv kz
    have q := h V vf Z zf m
    refine ⟨?_,q⟩
    rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    · exact e.trans (union_comm _ _)
  have row : ∀ U ∈ E, deg F U ≤ 1 + (if U = W then 1 else 0) := by
    intro U hu
    unfold deg adj
    rw [sum_boole,Nat.cast_id]
    by_cases uw : U = W
    · rw [ite_eq_left uw]
      by_cases few : (F.filter (fun V => (U ∩ V).card = 3)).card ≤ 1
      · omega
      have sub : F.filter (fun V => (U ∩ V).card = 3) ⊆ ({X,Y}:Finset (Finset α)) := by
        intro V hv
        have ex : ∃ Z ∈ F.filter (fun V => (U ∩ V).card = 3), V ≠ Z := by
          by_contra hn
          have one : F.filter (fun V => (U ∩ V).card = 3) ⊆ ({V}:Finset (Finset α)) := by
            intro Z hz
            exact mem_singleton.mpr (by by_contra k; exact hn ⟨Z,hz,Ne.symm k⟩)
          have q := card_le_card one
          rw [card_singleton] at q
          omega
        obtain ⟨Z,hz,ne⟩ := ex
        have q := (pair U hu hv hz ne).2
        simp only [mem_insert,mem_singleton]
        exact q.imp And.left And.left
      exact (card_le_card sub).trans card_le_two
    rw [ite_eq_right uw,add_zero]
    apply card_le_one.mpr
    intro V hv Z hz
    by_contra hn
    exact uw (pair U hu hv hz hn).1
  have p := sum_le_sum row
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_ite_eq'] at p
  split at p <;> omega

theorem large_bound (S : Finset α) (A : Finset (Finset α)) (a : α) (i : ℕ)
    (ground : S.card = 20) (fit : ∀ X ∈ A, X ⊆ S)
    (size : ∀ X ∈ A, X.card = 4) (_ha : a ∈ S)
    (type : i = 4 ∨ i = 6) (hi : (A.filter (a ∈ ·)).card = i+1) (hd : A.card ≤ 66)
    (spare : (∑ b ∈ S.erase a, max 0 ((((A.filter (a ∈ ·)).filter (b ∈ ·)).card : ℤ)-1))
      ≤ (i : ℤ)-4) :
    (∑ X ∈ A, ∑ Y ∈ A, if (X ∩ Y).card = 3 then (1:ℤ) else 0) ≤
    (star (A.card-i-1) : ℤ) + 2*(A.card-i-1 : ℕ) + (if i = 6 then 4 else 0) := by
  let F := fiber A a
  let E := A.filter (fun X => a ∉ X)
  change F.card = i+1 at hi
  have ex : (∑ b ∈ S.erase a, excess F b) ≤ (i : ℤ)-4 := spare
  have c := card_filter_add_card_filter_not (s := A) (a ∈ ·)
  change F.card + E.card = A.card at c
  have es : E.card ≤ 66 := by omega
  have sizeF : ∀ X ∈ F, X.card = 4 := fun X hx => size X (mem_filter.mp hx).1
  have sizeE : ∀ X ∈ E, X.card = 4 := fun X hx => size X (mem_filter.mp hx).1
  have fitF : ∀ X ∈ F, X ⊆ S := fun X hx => fit X (mem_filter.mp hx).1
  have atA : ∀ X ∈ F, a ∈ X := fun X hx => (mem_filter.mp hx).2
  have out : ∀ X ∈ E, a ∉ X := fun X hx => (mem_filter.mp hx).2
  have rest := star_bound S E (fun X hx => fit X (mem_filter.mp hx).1) sizeE es ground
  rw [castEdges] at rest ⊢
  have eq : E.card = A.card-i-1 := by omega
  rw [eq] at rest
  have split := decomposition (a ∈ ·) A
  change edges A = edges F + edges E + 2*(∑ U ∈ E, deg F U) at split
  have s : (∑ b ∈ S.erase a, excess F b) ≤ 2 := by rcases type with h|h <;> omega
  rcases adj_in F a sizeF atA fitF s with no|⟨X,hX,Y,hY,ne,adj,unique⟩
  · have z := edge_none no
    have cross := cross_none sizeF sizeE atA out no
    rcases type with t|t
    · rw [t,ite_eq_right (by decide : ¬ (4:ℕ)=6)]
      rw [t] at rest; rw [t] at eq
      omega
    · rw [t,ite_eq_left rfl]
      rw [t] at rest eq
      omega
  · have ti : i = 6 := by
      rcases type with h|h
      · exfalso
        have nz : a ∈ X ∩ Y := mem_inter.mpr ⟨atA X hX,atA Y hY⟩
        have e : ((X ∩ Y).erase a).card = 2 := by rw [card_erase_of_mem nz,adj]
        obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((X ∩ Y).erase a).card)
        have zz := mem_erase.mp hz
        have zs := mem_erase.mpr ⟨zz.1,fitF X hX (mem_inter.mp zz.2).1⟩
        have v := excess_pos hX hY ne (mem_inter.mp zz.2).1 (mem_inter.mp zz.2).2
        have w := single_le_sum (f := excess F) (fun b _ => le_max_left _ _) zs
        omega
      exact h
    have edge := edge_pair hX hY ne unique
    have cross := cross_pair sizeF sizeE atA out unique
    rw [ti,ite_eq_left rfl]
    rw [ti] at rest eq
    omega
end Walks

namespace Walks
open Finset
variable {α : Type*} [DecidableEq α]
variable {A : Finset (Finset α)} {S M T : Finset α}

theorem marked_clique_disjoint (h : SmallMarks S A M) (tc : T.card = 3)
    (large : 3 ≤ (A.filter (T ⊆ ·)).card) :
    Disjoint (marked A M) (A.filter (T ⊆ ·)) := by
  apply disjoint_left.mpr
  intro X hx hf
  let F := A.filter (T ⊆ ·)
  have subset : F.erase X ⊆ A.filter fun Y => (X ∩ Y).card = 3 := by
    intro Y hy
    obtain ⟨ne,hY⟩ := mem_erase.mp hy
    obtain ⟨ya,ty⟩ := mem_filter.mp hY
    have tx := (mem_filter.mp hf).2
    have xa := (mem_filter.mp hf).1
    have sub : T ⊆ X ∩ Y := fun b hb => mem_inter.mpr ⟨tx hb,ty hb⟩
    have lo := card_le_card sub
    have up := card_le_card (inter_subset_left : X ∩ Y ⊆ X)
    have x4 := h.size X xa
    have y4 := h.size Y ya
    refine mem_filter.mpr ⟨ya,?_⟩
    by_contra no
    have xx := eq_of_subset_of_card_le (inter_subset_left : X ∩ Y ⊆ X) (by omega)
    have yy := eq_of_subset_of_card_le (inter_subset_right : X ∩ Y ⊆ Y) (by omega)
    exact ne (yy.symm.trans xx)
  have c := card_le_card subset
  rw [card_erase_of_mem hf] at c
  have v := marked_neighbors h hx
  unfold deg adj at v
  rw [sum_boole,Nat.cast_id] at v
  change 3 ≤ F.card at large
  change F.card - 1 ≤ _ at c
  omega

theorem cap_choice (h : SmallMarks S A M) (ne : M.Nonempty) :
    ∃ t : ℕ, 12 ≤ t ∧ t ≤ 15 ∧
      (∀ T ∈ S.powersetCard 3, (A.filter (T ⊆ ·)).card ≤ t) ∧
      (12 < t → ∃ T ∈ S.powersetCard 3, (A.filter (T ⊆ ·)).card = t) := by
  have p := cap_small h ne
  rcases dichotomy (t := 14) p with low|hi
  · rcases dichotomy (t := 13) low with low|hi
    · rcases dichotomy (t := 12) low with low|hi
      · exact ⟨12,by decide,by decide,low,fun hn => False.elim (by omega)⟩
      · exact ⟨13,by decide,by decide,low,fun _ => hi⟩
    · exact ⟨14,by decide,by decide,low,fun _ => hi⟩
  · exact ⟨15,by decide,by decide,p,fun _ => hi⟩
end Walks


set_option autoImplicit false

/- At a five-set U, each block through U leaves four points outside U.
   The local estimates use this family of four-sets on the remaining twenty points. -/

namespace LocalCost
open Finset CoverFaces GlobalCounting FaceKernels
variable {α : Type*} [DecidableEq α] {S : Finset α} {B : Finset (Finset α)} {U : Finset α}

structure Link (S : Finset α) (B : Finset (Finset α)) (U : Finset α) : Prop where
  ground : S.card = 25
  fit : B ⊆ S.powersetCard 9
  face : U ∈ S.powersetCard 5
  cover : ∀ T ∈ S.powersetCard 6, ∃ X ∈ B, T ⊆ X

def extLevel (S U : Finset α) (j : ℕ) := (S.powersetCard j).filter (U ⊆ ·)
def n (B : Finset (Finset α)) (U : Finset α) (i : ℕ) := localPairs B U (5+i)
def P (B : Finset (Finset α)) (U : Finset α) := degree B U * (degree B U - 1)
def I (S : Finset α) (B : Finset (Finset α)) (U : Finset α) :=
  localSquare S B U + 4 * g B U

theorem n_nonneg (B : Finset (Finset α)) (U : Finset α) (i : ℕ) : 0 ≤ n B U i := by
  unfold n localPairs
  apply sum_nonneg
  intro X _
  apply sum_nonneg
  intro Y _
  split <;> decide

theorem w_nonneg (L : Link S B U) {T : Finset α} (ht : T ∈ S.powersetCard 6) :
    0 ≤ w B T := by
  obtain ⟨X,hx,tx⟩ := L.cover T ht
  have : 0 < (B.filter (T ⊆ ·)).card := card_pos.mpr ⟨X, mem_filter.mpr ⟨hx, tx⟩⟩
  rw [w, degree_card]
  omega

theorem sum_degree (L : Link S B U) (j : ℕ) (hj : 5 ≤ j) :
    (∑ T ∈ extLevel S U j, degree B T) =
      ((Nat.choose 4 (j-5)) : ℤ) * degree B U := by
  have hU := (mem_powersetCard.mp L.face).2
  have fit : ∀ X ∈ B, id X ⊆ S := fun _ h => (mem_powersetCard.mp (L.fit h)).1
  unfold extLevel degree
  rw [through B id _ fit (show U.card ≤ j by omega)]
  unfold mass
  rw [mul_sum]
  apply sum_congr rfl
  intro X hx
  simp only [id_eq, (mem_powersetCard.mp (L.fit hx)).2, hU]
  split <;> simp

theorem sum_w (L : Link S B U) : (∑ T ∈ extLevel S U 6, w B T) = 4*g B U := by
  obtain ⟨us,cu⟩ := mem_powersetCard.mp L.face
  have cnt : (extLevel S U 6).card = 20 := by
    rw [extLevel, card_filter_powersetCard_subset U S 6 us (by omega), cu, L.ground]
    decide
  unfold w g
  rw [sum_sub_distrib, sum_degree L 6 (by decide), sum_const, nsmul_eq_mul, cnt,
    show (Nat.choose 4 (6-5) : ℤ) = 4 by decide]
  omega

theorem g_nonneg (L : Link S B U) : 0 ≤ g B U := by
  have h : 0 ≤ ∑ T ∈ extLevel S U 6, w B T :=
    sum_nonneg fun T ht => w_nonneg L (mem_filter.mp ht).1
  rw [sum_w L] at h
  omega

private def pair (B : Finset (Finset α)) (U : Finset α) (f : ℕ → ℤ) : ℤ :=
  ∑ X ∈ B, ∑ Y ∈ B, if U ⊆ X ∩ Y then f ((X ∩ Y).card - 5) else 0

private theorem mass2 (B : Finset (Finset α)) (T : Finset α) :
    degree B T * degree B T =
      mass (B.sigma fun _ => B) (fun p => p.1 ∩ p.2) (fun _ => 1) T := by
  unfold degree mass
  rw [sum_mul_sum, sum_sigma]
  apply sum_congr rfl
  intro X _
  apply sum_congr rfl
  intro Y _
  have iff : T ⊆ X ∩ Y ↔ T ⊆ X ∧ T ⊆ Y :=
    ⟨fun h => ⟨Finset.Subset.trans h inter_subset_left, Finset.Subset.trans h inter_subset_right⟩,
      fun h _ ht => mem_inter.mpr ⟨h.1 ht, h.2 ht⟩⟩
  simp only [id_eq, iff]
  by_cases x : T ⊆ X <;> by_cases y : T ⊆ Y <;> simp [x,y]

private theorem pair_moment (L : Link S B U) (j : ℕ) (hj : 5 ≤ j) :
    (∑ T ∈ extLevel S U j, degree B T * degree B T) =
      pair B U (fun i => (i.choose (j-5) : ℤ)) := by
  have hU := (mem_powersetCard.mp L.face).2
  have fit : ∀ p ∈ B.sigma (fun _ => B), p.1 ∩ p.2 ⊆ S := by
    intro p hp
    exact Finset.Subset.trans inter_subset_left (mem_powersetCard.mp (L.fit (mem_sigma.mp hp).1)).1
  simp only [mass2, extLevel]
  rw [through _ _ _ fit (show U.card ≤ j by omega), sum_sigma]
  simp only [hU, mul_one, pair]

theorem diagonal (L : Link S B U) : n B U 4 = degree B U := by
  unfold n localPairs degree mass
  apply sum_congr rfl
  intro X hx
  rw [sum_eq_single_of_mem X hx]
  · simp [(mem_powersetCard.mp (L.fit hx)).2]
  · intro Y hy hne
    apply ite_eq_right
    intro h
    have ex : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left
      (by rw [h.2, (mem_powersetCard.mp (L.fit hx)).2])
    have ey : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right
      (by rw [h.2, (mem_powersetCard.mp (L.fit hy)).2])
    exact hne (ey.symm.trans ex)

private theorem split_pair (L : Link S B U) (f : ℕ → ℤ) :
    pair B U f = f 0 * n B U 0 + f 1 * n B U 1 + f 2 * n B U 2 +
      f 3 * n B U 3 + f 4 * degree B U := by
  rw [← diagonal L]
  unfold n pair localPairs
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro X hx
  apply sum_congr rfl
  intro Y _
  by_cases h : U ⊆ X ∩ Y
  · have lo := card_le_card h
    rw [(mem_powersetCard.mp L.face).2] at lo
    have hi : (X ∩ Y).card ≤ 9 :=
      (card_le_card inter_subset_left).trans (mem_powersetCard.mp (L.fit hx)).2.le
    have cases5 : (X ∩ Y).card = 5 ∨ (X ∩ Y).card = 6 ∨ (X ∩ Y).card = 7 ∨
        (X ∩ Y).card = 8 ∨ (X ∩ Y).card = 9 := by omega
    rcases cases5 with e|e|e|e|e <;> simp [h,e]
  · simp [h]

theorem pairs (L : Link S B U) :
    n B U 0 + n B U 1 + n B U 2 + n B U 3 = P B U := by
  have cut : extLevel S U 5 = {U} := by
    ext T
    simp only [extLevel, mem_filter, mem_singleton]
    constructor
    · intro h
      exact (eq_of_subset_of_card_le h.2 (le_of_eq
        ((mem_powersetCard.mp h.1).2.trans (mem_powersetCard.mp L.face).2.symm))).symm
    · rintro rfl
      exact ⟨L.face, Finset.Subset.refl _⟩
  have e := pair_moment L 5 (by decide)
  rw [cut, sum_singleton, split_pair L] at e
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul] at e
  rw [P, mul_sub, mul_one]
  omega

theorem fact_moment (L : Link S B U) (j : ℕ) (hj : 5 ≤ j) :
    (∑ T ∈ extLevel S U j, degree B T * (degree B T - 1)) =
      (Nat.choose 0 (j-5) : ℤ) * n B U 0 + (Nat.choose 1 (j-5) : ℤ) * n B U 1 +
      (Nat.choose 2 (j-5) : ℤ) * n B U 2 + (Nat.choose 3 (j-5) : ℤ) * n B U 3 := by
  simp only [mul_sub, mul_one, sum_sub_distrib]
  rw [pair_moment L j hj, split_pair L, sum_degree L j hj, add_sub_cancel_right]

theorem intersection (L : Link S B U) :
    I S B U = n B U 1 + 2 * n B U 2 + 3 * n B U 3 := by
  have h : I S B U = ∑ T ∈ extLevel S U 6, degree B T * (degree B T - 1) := by
    unfold I
    rw [← sum_w L]
    change (∑ T ∈ extLevel S U 6, w B T * w B T) + _ = _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    rw [w, sub_mul, one_mul]
    omega
  rw [h, fact_moment L 6 (by decide), show (Nat.choose 0 (6-5) : ℤ) = 0 by decide,
      zero_mul, zero_add, show (Nat.choose 1 (6-5) : ℤ) = 1 by decide, one_mul]
  rfl

theorem triple_moment (L : Link S B U) :
    (∑ D ∈ extLevel S U 8, degree B D * (degree B D - 1)) = n B U 3 := by
  rw [fact_moment L 8 (by decide), show (Nat.choose 0 (8-5) : ℤ) = 0 by decide,
    show (Nat.choose 1 (8-5) : ℤ) = 0 by decide, show (Nat.choose 2 (8-5) : ℤ) = 0 by decide,
    show (Nat.choose 3 (8-5) : ℤ) = 1 by decide]
  simp

theorem rank_bound (L : Link S B U) :
    17 * (I S B U + 2 * n B U 0 + n B U 1) ≤ 36 * P B U + 240 * degree B U := by
  obtain ⟨us,cu⟩ := mem_powersetCard.mp L.face
  have gr : (S \ U).card = 20 := by rw [card_sdiff_of_subset us, cu, L.ground]
  let A := B.filter (U ⊆ ·)
  have fit : ∀ X ∈ A, X \ U ⊆ S \ U := by
    intro X hx x h
    exact mem_sdiff.mpr ⟨(mem_powersetCard.mp (L.fit (mem_filter.mp hx).1)).1
      (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have size : ∀ X ∈ A, (X \ U).card = 4 := by
    intro X hx
    rw [card_sdiff_of_subset (mem_filter.mp hx).2,
      (mem_powersetCard.mp (L.fit (mem_filter.mp hx).1)).2, cu]
  have psd := indexed20 A (fun X => X \ U) (fun _ => 1) gr fit size
  have eq : pair B U coeff20 =
      ∑ X ∈ A, ∑ Y ∈ A, coeff20 ((X \ U) ∩ (Y \ U)).card * ((1 : ℤ)*1) := by
    unfold pair A
    simp only [sum_filter, mul_one]
    apply sum_congr rfl
    intro X _
    by_cases x : U ⊆ X
    · rw [ite_eq_left x]
      apply sum_congr rfl
      intro Y _
      by_cases y : U ⊆ Y
      · have both : U ⊆ X ∩ Y := fun _ h => mem_inter.mpr ⟨x h, y h⟩
        have cut : (X \ U) ∩ (Y \ U) = (X ∩ Y) \ U := by
          ext t; simp; tauto
        rw [ite_eq_left both, ite_eq_left y, cut, card_sdiff_of_subset both, cu]
      · have bad : ¬ U ⊆ X ∩ Y := fun h => y (Finset.Subset.trans h inter_subset_right)
        simp [bad,y]
    · rw [ite_eq_right x]
      apply sum_eq_zero
      intro Y _
      exact ite_eq_right fun h => x (Finset.Subset.trans h inter_subset_left)
  rw [← eq, split_pair L] at psd
  change 0 ≤ 12 * n B U 0 + (-39) * n B U 1 + 182 * n B U 2 +
    (-1365) * n B U 3 + 21840 * degree B U at psd
  have h0 := n_nonneg B U 0
  have h1 := n_nonneg B U 1
  have hi := intersection L
  have hp := pairs L
  omega

theorem triple_bound (L : Link S B U) :
    17 * n B U 3 ≤ 2 * P B U + 240 * degree B U := by
  have h := rank_bound L
  have hi := intersection L
  have hp := pairs L
  omega

def base (x : ℤ) := 217056 * (x*x) + 3170716 * x
def defect (S : Finset α) (B : Finset (Finset α)) (U : Finset α) :=
  4 * g B U * degree B U - I S B U

theorem cost_eq (L : Link S B U) :
    scaledCost S B U = base (g B U) - 221142 * P B U - 46821 * n B U 3 +
      221142 * n B U 0 + 42571 * n B U 1 := by
  have hi := intersection L
  have hp := pairs L
  unfold I at hi
  unfold scaledCost base
  change _ + 136000 * n B U 2 + 267750 * n B U 3 = _
  omega

theorem overlap_bound (L : Link S B U) :
    base (g B U) - 178571 * I S B U + 133875 * max 0 (I S B U - P B U) ≤
      scaledCost S B U := by
  have hi := intersection L
  have hp := pairs L
  have h0 := n_nonneg B U 0
  have h2 := n_nonneg B U 2
  have h3 := n_nonneg B U 3
  rw [cost_eq L]
  omega

theorem defect_bound (L : Link S B U) :
    base (g B U) - 44696 * (4 * g B U * degree B U) - 133875 * P B U +
      44696 * defect S B U ≤ scaledCost S B U := by
  have h := overlap_bound L
  unfold defect
  omega

theorem rank_cost (L : Link S B U) :
    17 * (base (g B U) - 221142 * P B U + 221142 * n B U 0 + 42571 * n B U 1) -
      46821 * (2 * P B U + 240 * degree B U) ≤ 17 * scaledCost S B U := by
  rw [cost_eq L]
  have h := triple_bound L
  omega

theorem w_le (B : Finset (Finset α)) {T : Finset α} (h : U ⊆ T) :
    w B T ≤ degree B U - 1 := by
  have sub : B.filter (T ⊆ ·) ⊆ B.filter (U ⊆ ·) := by
    intro X hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,Finset.Subset.trans h b⟩
  rw [w, degree_card, degree_card]
  have sz := card_le_card sub
  omega

theorem defect_sum (L : Link S B U) : defect S B U =
    ∑ T ∈ extLevel S U 6, w B T * (degree B U - 1 - w B T) := by
  unfold defect I
  simp only [mul_sub, mul_one, sum_sub_distrib, ← sum_mul, sum_w L]
  change _ = _ - (∑ T ∈ extLevel S U 6, w B T * w B T)
  unfold localSquare extLevel
  omega

theorem defect_nonneg (L : Link S B U) : 0 ≤ defect S B U := by
  rw [defect_sum L]
  apply sum_nonneg
  intro T ht
  exact mul_nonneg (w_nonneg L (mem_filter.mp ht).1)
    (sub_nonneg.mpr (w_le B (mem_filter.mp ht).2))

theorem cap_square (L : Link S B U) (k : ℤ)
    (cap : ∀ T ∈ extLevel S U 6, w B T ≤ k) :
    localSquare S B U ≤ (4*g B U) * k := by
  rw [← sum_w L, sum_mul]
  change (∑ T ∈ extLevel S U 6, w B T * w B T) ≤ _
  exact sum_le_sum fun T ht => mul_le_mul_of_nonneg_left (cap T ht)
    (w_nonneg L (mem_filter.mp ht).1)

theorem sum_cap (L : Link S B U) {T : Finset α} (ht : T ∈ extLevel S U 6) :
    w B T ≤ 4*g B U := by
  rw [← sum_w L]
  exact single_le_sum (fun V hv => w_nonneg L (mem_filter.mp hv).1) ht

theorem low_degree (L : Link S B U) (hg : g B U ≤ 1) :
    (0 ≤ scaledCost S B U ∨
      (g B U = 1 ∧ ∃ T ∈ extLevel S U 6, w B T = 4)) ∧
    88 ≤ scaledCost S B U + 183736 := by
  have sq := cap_square L (4*g B U) (fun _ h => sum_cap L h)
  have h2 := n_nonneg B U 2
  have h3 := n_nonneg B U 3
  have hg0 := g_nonneg L
  have h : scaledCost S B U = 217056 * (g B U * g B U) + 2456432 * g B U -
      178571 * localSquare S B U + 136000 * n B U 2 + 267750 * n B U 3 := rfl
  rcases (show g B U = 0 ∨ g B U = 1 by omega) with z|z
  · rw [z] at h sq
    omega
  · rw [z] at h sq
    refine ⟨?_, by omega⟩
    by_cases e : ∃ T ∈ extLevel S U 6, w B T = 4
    · exact Or.inr ⟨z,e⟩
    · have small := cap_square L 3 (by
        intro T ht
        have lt := sum_cap L ht
        have ne : w B T ≠ 4 := fun he => e ⟨T,ht,he⟩
        omega)
      omega

/-- After removing one entry, bound the residual square by the residual sum times a cap. -/
theorem erase_cap (L : Link S B U) {T : Finset α} (ht : T ∈ extLevel S U 6)
    (k : ℤ) (cap : ∀ V ∈ (extLevel S U 6).erase T, w B V ≤ k) :
    localSquare S B U ≤ w B T * w B T + (4*g B U - w B T) * k := by
  have e := sum_erase_add _ (w B) ht
  rw [sum_w L] at e
  have er : (∑ V ∈ (extLevel S U 6).erase T, w B V) = 4*g B U - w B T := by omega
  have bound : (∑ V ∈ (extLevel S U 6).erase T, w B V * w B V) ≤
      ∑ V ∈ (extLevel S U 6).erase T, w B V * k := by
    apply sum_le_sum
    intro V hv
    exact mul_le_mul_of_nonneg_left (cap V hv) (w_nonneg L (mem_filter.mp (mem_erase.mp hv).2).1)
  rw [← sum_mul, er] at bound
  have eq := sum_erase_add _ (fun V => w B V * w B V) ht
  change (∑ V ∈ extLevel S U 6, w B V * w B V) ≤ _
  omega

theorem erase_le (L : Link S B U) {T V : Finset α} (ht : T ∈ extLevel S U 6)
    (hv : V ∈ (extLevel S U 6).erase T) : w B V ≤ 4*g B U - w B T := by
  have e := sum_erase_add _ (w B) ht
  rw [sum_w L] at e
  have bound : w B V ≤ ∑ W ∈ (extLevel S U 6).erase T, w B W :=
    single_le_sum (fun W hw => w_nonneg L (mem_filter.mp (mem_erase.mp hw).2).1) hv
  omega

theorem no_edges (L : Link S B U) {T V : Finset α} (ht : T ∈ extLevel S U 6)
    (hv : V ∈ (extLevel S U 6).erase T) (full : w B T + w B V = 4*g B U) :
    n B U 3 = 0 := by
  have zero : ∀ W ∈ ((extLevel S U 6).erase T).erase V, w B W ≤ 0 := by
    intro W hw
    have e := sum_erase_add _ (w B) ht
    rw [sum_w L] at e
    have f := sum_erase_add _ (w B) hv
    have b : w B W ≤ ∑ J ∈ ((extLevel S U 6).erase T).erase V, w B J :=
      single_le_sum (fun J hj => w_nonneg L (mem_filter.mp (mem_erase.mp
        (mem_erase.mp hj).2).2).1) hw
    omega
  unfold n localPairs
  apply sum_eq_zero
  intro X hx
  apply sum_eq_zero
  intro Y hy
  apply ite_eq_right
  rintro ⟨sub,sz⟩
  have cu := (mem_powersetCard.mp L.face).2
  have cnt : (extLevel (X ∩ Y) U 6).card = 3 := by
    rw [extLevel, card_filter_powersetCard_subset U (X ∩ Y) 6 sub (by omega), sz, cu]
    decide
  have ne : X ≠ Y := by
    intro eq
    rw [eq,inter_self,(mem_powersetCard.mp (L.fit hy)).2] at sz
    omega
  have small : extLevel (X ∩ Y) U 6 ⊆ ({T,V} : Finset (Finset α)) := by
    intro W hw
    obtain ⟨h,u⟩ := mem_filter.mp hw
    obtain ⟨s,c⟩ := mem_powersetCard.mp h
    have sx := Finset.Subset.trans s inter_subset_left
    have sy := Finset.Subset.trans s inter_subset_right
    have ws : W ∈ extLevel S U 6 := mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨Finset.Subset.trans sx (mem_powersetCard.mp (L.fit hx)).1, c⟩,u⟩
    by_cases wt : W = T
    · simp [wt]
    by_cases wv : W = V
    · simp [wv]
    have h0 := zero W (mem_erase.mpr ⟨wv, mem_erase.mpr ⟨wt,ws⟩⟩)
    have sub2 : ({X,Y} : Finset (Finset α)) ⊆ B.filter (W ⊆ ·) := by
      intro Z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨hx,sx⟩
      · exact mem_filter.mpr ⟨hy,sy⟩
    have b := card_le_card sub2
    rw [card_insert_of_notMem (by simpa using ne),card_singleton] at b
    rw [w,degree_card] at h0
    omega
  have b := card_le_card small
  have nev := (mem_erase.mp hv).1
  rw [card_insert_of_notMem (by simpa using Ne.symm nev),card_singleton] at b
  omega

/-- A six-mark sender of type A or B needs exactly one of the indicated budgets.
    The three positive remainders (including low_degree) are 88, 16 and 90. -/
theorem seven_special (L : Link S B U) (hg : g B U = 2)
    {T : Finset α} (ht : T ∈ extLevel S U 6) (hw : w B T = 6) :
    ((∃ V ∈ (extLevel S U 6).erase T, w B V = 2) ∧
      n B U 3 = 0 ∧ 16 ≤ scaledCost S B U + 545768) ∨
    ((∀ V ∈ (extLevel S U 6).erase T, w B V ≤ 1) ∧
      90 ≤ scaledCost S B U + 469200) := by
  have p42 : P B U = 42 := by
    have d : degree B U = 7 := by unfold g at hg; omega
    rw [P,d]
    decide
  have h := overlap_bound L
  rw [p42, I,hg, show base 2 = 7209656 by decide] at h
  by_cases ex : ∃ V ∈ (extLevel S U 6).erase T, w B V = 2
  · refine Or.inl ⟨ex,?_⟩
    obtain ⟨V,hv,h2⟩ := ex
    have e := no_edges L ht hv (by omega)
    have bound := erase_cap L ht 2 (fun _ v => by have := erase_le L ht v; omega)
    rw [hg,hw] at bound
    have hp := pairs L
    have hi := intersection L
    rw [I,hg] at hi
    have h0 := n_nonneg B U 0
    have hc := cost_eq L
    rw [hg, show base 2 = 7209656 by decide] at hc
    exact ⟨e,by omega⟩
  · have small : ∀ V ∈ (extLevel S U 6).erase T, w B V ≤ 1 := by
      intro V hv
      have := erase_le L ht hv
      have ne : w B V ≠ 2 := fun h2 => ex ⟨V,hv,h2⟩
      omega
    have bound := erase_cap L ht 1 small
    rw [hg,hw] at bound
    exact Or.inr ⟨small,by omega⟩


/-- Fix a high-replication extension T. Every ordered pair through T
    contributes at most one or two other common labels off the diagonal. -/
theorem anchor_bound (L : Link S B U) {T : Finset α} (ht : T ∈ extLevel S U 6) :
    (∑ D ∈ extLevel S T 7, degree B D * (degree B D - 1)) ≤ n B U 2 + 2*n B U 3 := by
  have ct := (mem_powersetCard.mp (mem_filter.mp ht).1).2
  have fit : ∀ p ∈ B.sigma (fun _ => B), p.1 ∩ p.2 ⊆ S := by
    intro p hp
    exact Finset.Subset.trans inter_subset_left (mem_powersetCard.mp (L.fit (mem_sigma.mp hp).1)).1
  have fit1 : ∀ X ∈ B, id X ⊆ S := fun _ h => (mem_powersetCard.mp (L.fit h)).1
  simp only [mul_sub,mul_one,sum_sub_distrib,mass2,extLevel]
  rw [through _ _ _ fit (show T.card ≤ 7 by omega), sum_sigma]
  have diag : (∑ D ∈ (S.powersetCard 7).filter (T ⊆ ·), degree B D) =
      ∑ X ∈ B, ∑ Y ∈ B, if T ⊆ X ∩ Y ∧ X = Y then (3:ℤ) else 0 := by
    unfold degree
    rw [through B id _ fit1 (show T.card ≤ 7 by omega)]
    apply sum_congr rfl
    intro X hx
    rw [sum_eq_single_of_mem X hx]
    · simp only [inter_self,id_eq,ct,(mem_powersetCard.mp (L.fit hx)).2,eq_self,and_true]
      rfl
    · intro Y _ ne
      exact ite_eq_right fun h => ne h.2.symm
  rw [diag]
  unfold n localPairs
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro X hx
  apply sum_le_sum
  intro Y hy
  have cx := (mem_powersetCard.mp (L.fit hx)).2
  have cy := (mem_powersetCard.mp (L.fit hy)).2
  by_cases h : T ⊆ X ∩ Y
  · have u := Finset.Subset.trans (mem_filter.mp ht).2 h
    by_cases e : X = Y
    · subst Y
      simp only [inter_self,cx] at h u ⊢
      simp only [h,ct,ite_true,and_true,u]
      decide
    · have lo := card_le_card h
      have hi : (X ∩ Y).card < 9 := by
        by_contra! hh
        have ex : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
        have ey : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact e (ex.symm.trans ey)
      have cs : (X ∩ Y).card = 6 ∨ (X ∩ Y).card = 7 ∨ (X ∩ Y).card = 8 := by omega
      rcases cs with k|k|k <;> simp only [h,u,ct,e,k,and_false,ite_false,and_true,true_and,ite_true] <;> decide
  · simp only [h,false_and,ite_false]
    split <;> split <;> decide

theorem coextension (L : Link S B U) {T V : Finset α} (ht : T ∈ extLevel S U 6)
    (hv : V ∈ (extLevel S U 6).erase T) :
    T ∪ V ∈ extLevel S T 7 ∧ w B T + w B V + 2 - degree B U ≤ degree B (T ∪ V) := by
  obtain ⟨ne,hv'⟩ := mem_erase.mp hv
  obtain ⟨st,ut⟩ := mem_filter.mp ht
  obtain ⟨sv,uv⟩ := mem_filter.mp hv'
  obtain ⟨ts,ct⟩ := mem_powersetCard.mp st
  obtain ⟨vs,cv⟩ := mem_powersetCard.mp sv
  have cu := (mem_powersetCard.mp L.face).2
  have sb : U ⊆ T ∩ V := fun _ h => mem_inter.mpr ⟨ut h,uv h⟩
  have low := card_le_card sb
  have hi : (T ∩ V).card < 6 := by
    by_contra! hh
    have et : T ∩ V = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have ev : T ∩ V = V := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ne (ev.symm.trans et)
  have c := card_union_add_card_inter T V
  refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset ts vs,by omega⟩,subset_union_left⟩,?_⟩
  have sub : (B.filter (T ⊆ ·)) ∪ (B.filter (V ⊆ ·)) ⊆ B.filter (U ⊆ ·) := by
    intro X hx
    rcases mem_union.mp hx with h|h
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,Finset.Subset.trans ut (mem_filter.mp h).2⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,Finset.Subset.trans uv (mem_filter.mp h).2⟩
  have eq : B.filter (T ⊆ ·) ∩ B.filter (V ⊆ ·) = B.filter (T ∪ V ⊆ ·) := by
    ext X
    simp only [mem_inter,mem_filter,union_subset_iff]
    tauto
  have bound := card_le_card sub
  have e := card_union_add_card_inter (B.filter (T ⊆ ·)) (B.filter (V ⊆ ·))
  rw [eq] at e
  simp only [w,degree_card]
  omega

theorem forced_overlap (L : Link S B U) {T V : Finset α} (ht : T ∈ extLevel S U 6)
    (hv : V ∈ (extLevel S U 6).erase T) (hg : g B U = 2)
    (h5 : w B T = 5) (h3 : w B V = 3) : 6 ≤ n B U 2 + 2 * n B U 3 := by
  obtain ⟨mem,ge⟩ := coextension L ht hv
  have d : 3 ≤ degree B (T ∪ V) := by unfold g at hg; omega
  have c : (3:ℤ) * 2 ≤ degree B (T ∪ V) * (degree B (T ∪ V) - 1) :=
    mul_le_mul d (by omega) (by decide) (by omega)
  have pos : ∀ D ∈ extLevel S T 7, 0 ≤ degree B D * (degree B D - 1) := by
    intro D _
    by_cases h : degree B D = 0
    · simp [h]
    have nz : 0 ≤ degree B D := by rw [degree_card]; omega
    exact mul_nonneg nz (by omega)
  exact le_trans c (le_trans (single_le_sum pos mem) (anchor_bound L ht))

theorem seven_ordinary (L : Link S B U) (hg : g B U = 2)
    (ho : ∀ T ∈ extLevel S U 6, w B T ≠ 6) :
    localSquare S B U ≤ 34 ∧ 0 ≤ scaledCost S B U := by
  have cost : scaledCost S B U = 5781088 - 178571 * localSquare S B U +
      136000 * n B U 2 + 267750 * n B U 3 := by
    rw [scaledCost,hg]
    rfl
  have h2 := n_nonneg B U 2
  have h3 := n_nonneg B U 3
  by_cases ex : ∃ T ∈ extLevel S U 6, w B T = 5
  · obtain ⟨T,ht,h5⟩ := ex
    have b := erase_cap L ht 3 (fun _ hv => by have := erase_le L ht hv; omega)
    rw [hg,h5] at b
    by_cases ex3 : ∃ V ∈ (extLevel S U 6).erase T, w B V = 3
    · obtain ⟨V,hv,e3⟩ := ex3
      have good := forced_overlap L ht hv hg h5 e3
      omega
    · have sq := erase_cap L ht 2 (by
        intro V hv
        have bound := erase_le L ht hv
        have ne : w B V ≠ 3 := fun h => ex3 ⟨V,hv,h⟩
        omega)
      rw [hg,h5] at sq
      omega
  · have b := cap_square L 4 (by
      intro T ht
      have h6 := ho T ht
      have h5 : w B T ≠ 5 := fun z => ex ⟨T,ht,z⟩
      have hw := w_le B (mem_filter.mp ht).2
      unfold g at hg
      omega)
    omega

/-- Conservative credits minus group cost at g≥180, in units of 1/100000.
    The numerical bound is proved here. Assignment of the credits
    and payment of marks out of n₀,n₁ remain separate. -/
def tailEnvelope (x d : ℤ) :=
  x * (32719*x - 1903200) - 27020*d + 4*d*(213000 - 5140*x)

theorem tail (L : Link S B U) (big : 180 ≤ g B U) :
    25 * (221142 * n B U 0 + 42571 * n B U 1 + 136000*133) ≤
      25 * scaledCost S B U + 34 * tailEnvelope (g B U) (degree B U) := by
  have e : degree B U = g B U + 5 := by unfold g; omega
  have p : P B U = g B U * g B U + 9*g B U + 20 := by
    rw [P,e,add_mul,mul_sub,mul_add,mul_comm (g B U) 5,mul_one,mul_sub,mul_add,mul_one]
    omega
  have tailE : tailEnvelope (g B U) (degree B U) =
      12159 * (g B U * g B U) - 1181020 * g B U + 4124900 := by
    rw [tailEnvelope,e,mul_sub,mul_left_comm (g B U) 32719,mul_comm (g B U) 1903200,
      mul_add,mul_add,add_mul,mul_sub,mul_sub,mul_assoc,mul_assoc,mul_assoc,mul_assoc]
    rw [mul_comm (g B U) 213000,mul_left_comm (g B U) 5140]
    omega
  have h := rank_cost L
  rw [base,p,e] at h
  rw [tailE]
  have q : 0 ≤ (g B U - 180)*(g B U - 180) := mul_nonneg (by omega) (by omega)
  rw [sub_mul,mul_sub,mul_comm (g B U) 180,mul_sub] at q
  omega

def forced (B : Finset (Finset α)) (U T V : Finset α) : ℤ :=
  max 0 (w B T + w B V + 2 - degree B U)

theorem anchor_inj (L : Link S B U) {T : Finset α} (ht : T ∈ extLevel S U 6) :
    Set.InjOn (fun V => T ∪ V) ↑((extLevel S U 6).erase T) := by
  intro V hv W hw eq
  obtain ⟨ne,hv'⟩ := mem_erase.mp hv
  have ht' := (mem_filter.mp ht).1
  have ct := (mem_powersetCard.mp ht').2
  obtain ⟨v,uv⟩ := mem_filter.mp hv'
  obtain ⟨w,uw⟩ := mem_filter.mp (mem_erase.mp hw).2
  have cv := (mem_powersetCard.mp v).2
  have cw := (mem_powersetCard.mp w).2
  have cu := (mem_powersetCard.mp L.face).2
  have sb : U ⊆ T ∩ V := fun _ h => mem_inter.mpr ⟨(mem_filter.mp ht).2 h,uv h⟩
  have hi : (T ∩ V).card < 6 := by
    by_contra! hh
    have et : T ∩ V = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have ev : T ∩ V = V := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ne (ev.symm.trans et)
  have cut : U = T ∩ V := eq_of_subset_of_card_le sb (by omega)
  apply eq_of_subset_of_card_le _ (by omega)
  intro x hx
  change T ∪ V = T ∪ W at eq
  have t : x ∈ T ∪ W := eq ▸ (show x ∈ T ∪ V from mem_union.mpr (Or.inr hx))
  rcases mem_union.mp t with y|y
  · apply uw
    rw [cut]
    exact mem_inter.mpr ⟨y,hx⟩
  · exact y

private theorem falling_mono {a b : ℤ} (ha : 0 ≤ a) (ab : a ≤ b) :
    a*(a-1) ≤ b*(b-1) := by
  by_cases hb : b = 0
  · rw [hb,show a = 0 by omega]
  by_cases hz : a = 0
  · rw [hz,zero_mul]
    exact mul_nonneg (by omega) (by omega)
  exact mul_le_mul ab (by omega) (by omega) (by omega)

theorem forced_sum (L : Link S B U) {T : Finset α} (ht : T ∈ extLevel S U 6) :
    (∑ V ∈ (extLevel S U 6).erase T, forced B U T V * (forced B U T V - 1)) ≤
      n B U 2 + 2*n B U 3 := by
  let f := fun (D : Finset α) => degree B D * (degree B D - 1)
  let A := (extLevel S U 6).erase T
  have sub : A.image (fun V => T ∪ V) ⊆ extLevel S T 7 := by
    intro D hd
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hd
    exact (coextension L ht hv).1
  have inc : (∑ D ∈ A.image (fun V => T ∪ V), f D) ≤ ∑ D ∈ extLevel S T 7, f D := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intro D _ _
    have d : 0 ≤ degree B D := by rw [degree_card]; omega
    simpa only [zero_mul] using falling_mono (show (0:ℤ) ≤ 0 by decide) d
  rw [sum_image (anchor_inj L ht)] at inc
  refine le_trans ?_ (le_trans inc (anchor_bound L ht))
  apply sum_le_sum
  intro V hv
  apply falling_mono
  · exact le_max_left _ _
  · have d : 0 ≤ degree B (T ∪ V) := by rw [degree_card]; omega
    exact max_le d (coextension L ht hv).2

theorem partition_bound (L : Link S B U) {T : Finset α} (ht : T ∈ extLevel S U 6) :
    base (g B U) - 178571 * I S B U + 133875 *
      max (max 0 (I S B U - P B U))
        (∑ V ∈ (extLevel S U 6).erase T, forced B U T V * (forced B U T V - 1)) ≤
      scaledCost S B U := by
  have a := overlap_bound L
  have b := forced_sum L ht
  have c := n_nonneg B U 2
  have hi := intersection L
  have hp := pairs L
  rw [cost_eq L] at a ⊢
  omega

theorem degree_nonneg (B : Finset (Finset α)) (D : Finset α) : 0 ≤ degree B D := by
  rw [degree_card]; omega

theorem eight_cap (L : Link S B U) {D : Finset α} (hd : D ∈ extLevel S U 8) :
    degree B D ≤ 17 := by
  obtain ⟨ds,cd⟩ := mem_powersetCard.mp (mem_filter.mp hd).1
  have sub : B.filter (D ⊆ ·) ⊆ (S.powersetCard 9).filter (D ⊆ ·) := by
    intro X hx
    exact mem_filter.mpr ⟨L.fit (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have bound := card_le_card sub
  rw [card_filter_powersetCard_subset D S 9 ds (by omega),cd,L.ground,
    show Nat.choose (25-8) (9-8) = 17 by decide] at bound
  rw [degree_card]
  omega

def near (S : Finset α) (B : Finset (Finset α)) (U : Finset α) :=
  (extLevel S U 8).filter (fun D => 13 ≤ degree B D)

theorem near_sum (L : Link S B U) :
    (∑ D ∈ near S B U, degree B D) ≤ 4 * degree B U := by
  have h := sum_degree L 8 (by decide)
  rw [show (Nat.choose 4 (8-5) : ℤ) = 4 by decide] at h
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun D _ _ => degree_nonneg B D)

theorem near_edges (L : Link S B U) :
    (∑ D ∈ near S B U, degree B D * (degree B D - 1)) ≤ n B U 3 := by
  rw [← triple_moment L]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro D _ _
  simpa only [zero_mul] using falling_mono (show (0:ℤ) ≤ 0 by decide) (degree_nonneg B D)

/-- Any common-denominator lower price per ordered edge gives K after scaling.
    Positive prices can be kept separately via max. -/
theorem K_bound (L : Link S B U) (price : ℤ → ℤ) (k : ℤ) (neg : k ≤ 0)
    (lo : ∀ j : ℤ, 13 ≤ j → j ≤ 17 → k*(j*(j-1)) ≤ price j) :
    k*(2 * P B U + 240 * degree B U) +
      17 * (∑ D ∈ near S B U, max 0 (price (degree B D))) ≤
    17 * (∑ D ∈ near S B U, price (degree B D)) := by
  have h : (∑ D ∈ near S B U, (k * (degree B D * (degree B D - 1)) +
      max 0 (price (degree B D)))) ≤ ∑ D ∈ near S B U, price (degree B D) := by
    apply sum_le_sum
    intro D hd
    obtain ⟨s,b⟩ := mem_filter.mp hd
    have e := lo _ b (eight_cap L s)
    have f : k * (degree B D * (degree B D - 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg neg (mul_nonneg (by omega) (by omega))
    omega
  rw [sum_add_distrib,← mul_sum] at h
  have edges := near_edges L
  have cap := triple_bound L
  have t := mul_le_mul_of_nonpos_left (show
    17 * (∑ D ∈ near S B U, degree B D * (degree B D - 1)) ≤
      2 * P B U + 240 * degree B U by omega) neg
  rw [mul_left_comm k 17] at t
  omega

/-- The same degree-six or degree-seven link cannot have two centers. -/
theorem unique_center (L : Link S B U) {T V : Finset α}
    (ht : T ∈ extLevel S U 6) (hv : V ∈ extLevel S U 6)
    (htop : 2*g B U < w B T) (vtop : 2*g B U < w B V) : T = V := by
  by_contra ne
  have e := erase_le L ht (mem_erase.mpr ⟨Ne.symm ne,hv⟩)
  omega

/-- A shared face of two distinct degree-seven centers is ordinary:
    at least eight blocks are required there. -/
theorem shared_face (L : Link S B U) {T V : Finset α}
    (ht : T ∈ extLevel S U 6) (hv : V ∈ extLevel S U 6)
    (ne : T ≠ V) (ct : degree B T = 7) (cv : degree B V = 7) :
    8 ≤ degree B U := by
  have e := erase_le L ht (mem_erase.mpr ⟨Ne.symm ne,hv⟩)
  unfold w g at e
  omega

/-- Distinct centers of degree five force a link above the six-member exception. -/
theorem shared_five (L : Link S B U) {T V : Finset α}
    (ht : T ∈ extLevel S U 6) (hv : V ∈ extLevel S U 6)
    (ne : T ≠ V) (ct : degree B T = 5) (cv : degree B V = 5) :
    7 ≤ degree B U := by
  have e := erase_le L ht (mem_erase.mpr ⟨Ne.symm ne,hv⟩)
  unfold w g at e
  omega

/-- Restrict the credit table to the top band (rate 260/10000).
    No rounding. Units here are 1/10⁸. -/
def tailCredit (x j : ℤ) : ℤ :=
  let cost := fun (c s z : ℤ) => 100000*(c-s*(x+5-j))-1011*z*260*x
  if j = 13 then cost 2988 114 0 else
  if j = 14 then cost 8577 276 20 else
  if j = 15 then cost 15545 435 53 else
  if j = 16 then cost 20752 508 69 else
  if j = 17 then cost 28393 663 80 else 0

theorem tailCredit_bound (x j : ℤ) (big : 180 ≤ x) (lo : 13 ≤ j) (hi : j ≤ 17) :
    (213000000 - 5140000*x) * j ≤ tailCredit x j := by
  have cs : j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl <;> simp [tailCredit] <;> omega

theorem tail_sum (L : Link S B U) (big : 180 ≤ g B U) :
    (213000000 - 5140000*g B U) * (4 * degree B U) ≤
    ∑ D ∈ near S B U, tailCredit (g B U) (degree B D) := by
  refine le_trans (mul_le_mul_of_nonpos_left (near_sum L) (by omega :
    213000000 - 5140000*g B U ≤ 0)) ?_
  rw [mul_sum]
  exact sum_le_sum fun D h => tailCredit_bound _ _ big
    (mem_filter.mp h).2 (eight_cap L (mem_filter.mp h).1)

/-- Tail charges in common units: cost 1/136000, eight-credits 1/10⁸,
    old-test lower envelope 1/100000 and groups 1351/1000.
    u counts disjoint five-member groups. No mark-incidence assumption here. -/
theorem tail_balance (L : Link S B U) (big : 180 ≤ g B U)
    (u : ℤ) (groups : 5*u ≤ degree B U) :
    12500 * (221142 * n B U 0 + 42571 * n B U 1 + 136000*133 + 183736*u) ≤
    12500 * scaledCost S B U + 17000 * (g B U * (32719*g B U - 1903200)) +
      17 * (∑ D ∈ near S B U, tailCredit (g B U) (degree B D)) := by
  have h := tail L big
  have e := tail_sum L big
  rw [tailEnvelope, mul_comm (4 * degree B U)] at h
  rw [sub_mul,mul_assoc] at e
  rw [sub_mul (213000:ℤ),mul_assoc (5140:ℤ)] at h
  omega

/-- Quadratic slack left when an entry cannot be filled to the cap. -/
def slack (m x : ℤ) := x*(m-x)

theorem slack_add (m x y : ℤ) (mx : 0 ≤ x) (my : 0 ≤ y) (xm : x ≤ m) (ym : y < m) :
    slack m ((x+y)%m) ≤ slack m x + slack m y := by
  unfold slack
  by_cases h : x + y < m
  · rw [Int.emod_eq_of_lt (by omega) h]
    have n := mul_nonneg mx my
    simp only [add_mul,mul_sub,mul_add,mul_comm y x]
    omega
  · have e : (x+y)%m = x+y-m := by
      have c : x+y-m+m = x+y := by omega
      exact (congrArg (fun t => t % m) c.symm).trans
        ((Int.add_emod_right _ _).trans (Int.emod_eq_of_lt (by omega) (by omega)))
    rw [e]
    have n := mul_nonneg (show 0 ≤ m-x by omega) (show 0 ≤ m-y by omega)
    simp only [add_mul,mul_sub,mul_add,sub_mul,mul_comm y x,mul_comm m x,mul_comm m y] at n ⊢
    omega

theorem fill_le {ι : Type*} (D : Finset ι) (f : ι → ℤ) (m : ℤ) (pos : 0 < m)
    (bound : ∀ i ∈ D, 0 ≤ f i ∧ f i ≤ m) :
    slack m ((∑ i ∈ D, f i)%m) ≤ ∑ i ∈ D, slack m (f i) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [slack]
  | @insert a D ha ih =>
    obtain ⟨lo,hi⟩ := bound a (mem_insert_self a D)
    have sub := ih fun i h => bound i (mem_insert_of_mem h)
    have e := slack_add m (f a) ((∑ i ∈ D, f i)%m) lo (Int.emod_nonneg _ (by omega)) hi
      (Int.emod_lt_of_pos _ pos)
    rw [Int.add_emod_emod] at e
    rw [sum_insert ha,sum_insert ha]
    omega

def fee (h : ℤ) : ℤ :=
  if h = 1 then 234600 else if h = 2 then 545768 else if h = 4 then 918680 else
  if h = 6 then 1407600 else 0

def bill (B M : Finset (Finset α)) := ∑ T ∈ M, fee (w B T)
def units (B M : Finset (Finset α)) := ∑ T ∈ M, w B T

def bare (x : ℤ) :=
  base x - 44696*(4*x*(x+5)) - 133875*((x+5)*(x+4))

theorem cost_slack (L : Link S B U) :
    bare (g B U) + 44696 * (∑ T ∈ extLevel S U 6, slack (g B U+4) (w B T)) ≤
      scaledCost S B U := by
  have h := defect_bound L
  have d : degree B U = g B U + 5 := by unfold g; omega
  rw [defect_sum L, P, d, show g B U+5-1 = g B U+4 by omega] at h
  exact h

theorem small_fill (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6)
    (sm : ∀ T ∈ M, w B T = 1 ∨ w B T = 2) :
    bare (g B U) + (44696*(g B U + 2) - 272884)*units B M +
      44696*slack (g B U+4) ((4*g B U-units B M)%(g B U+4)) + bill B M ≤
    scaledCost S B U := by
  have k := g_nonneg L
  let A := extLevel S U 6 \ M
  have bound : ∀ T ∈ A, 0 ≤ w B T ∧ w B T ≤ g B U + 4 := by
    intro T ht
    obtain ⟨h,u⟩ := mem_filter.mp (mem_sdiff.mp ht).1
    have d := w_le B u
    unfold g
    exact ⟨w_nonneg L h,by omega⟩
  have fill := fill_le A (w B) (g B U + 4) (by omega) bound
  have remove : (∑ T ∈ A, w B T) = 4*g B U-units B M := by
    rw [← sum_w L,← sum_sdiff sub]
    unfold A units
    omega
  rw [remove] at fill
  have marked : (44696*(g B U + 2) - 272884)*units B M + bill B M ≤
      44696 * ∑ T ∈ M, slack (g B U+4) (w B T) := by
    rw [units,bill,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro T ht
    rcases sm T ht with h|h <;> rw [h] <;> simp [slack,fee] <;> omega
  have c := cost_slack L
  rw [← sum_sdiff sub] at c
  unfold A at fill
  omega

theorem units_bounds (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6) :
    0 ≤ units B M ∧ units B M ≤ 4*g B U := by
  rw [← sum_w L]
  exact ⟨sum_nonneg fun T ht => w_nonneg L (mem_filter.mp (sub ht)).1,
    sum_le_sum_of_subset_of_nonneg sub fun T ht _ => w_nonneg L (mem_filter.mp ht).1⟩

def packedFloor (x j : ℤ) := bare x + (44696*(x+2)-272884)*j +
  44696*slack (x+4) ((4*x-j)%(x+4))

set_option maxHeartbeats 2000000 in
private theorem fill_grid : ∀ i : Fin 4, ∀ j : Fin 41,
    (j.val : ℤ) ≤ 4*(7+i.val) → (j.val : ℤ) ≠ 1 →
    (7+(i.val : ℤ) ≠ 10 ∨ (j.val : ℤ) ≠ 0) →
    183736 * ((7+(i.val : ℤ)+5)/5) + 198560 ≤ packedFloor (7+i.val) j.val := by decide

theorem fill_range (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6)
    (sm : ∀ T ∈ M, w B T = 1 ∨ w B T = 2) (low : 7 ≤ g B U) (high : g B U ≤ 10)
    (pairing : units B M ≠ 1) (skip : g B U ≠ 10 ∨ units B M ≠ 0)
    (u : ℤ) (groups : 5*u ≤ degree B U) :
    183736*u + bill B M + 198560 ≤ scaledCost S B U := by
  have h := units_bounds L M sub
  let i : Fin 4 := ⟨(g B U-7).toNat,by omega⟩
  let j : Fin 41 := ⟨(units B M).toNat,by omega⟩
  have ei : 7+(i.val : ℤ) = g B U := by unfold i; simp only; omega
  have ej : (j.val : ℤ) = units B M := by unfold j; simp only; omega
  have f := fill_grid i j
  rw [ei,ej] at f
  have grid := f h.2 pairing skip
  have app : packedFloor (g B U) (units B M) + bill B M ≤ scaledCost S B U := small_fill L M sub sm
  have d : degree B U = g B U + 5 := by unfold g; omega
  omega

def r4 (x : ℤ) := min 178784 (44696*x-229670)
def r6 (x : ℤ) := min (r4 x) (44696*(x-2)-234600)

private theorem ordinary_entry {x h : ℤ} (nn : 0 ≤ h) (cap : h ≤ x) :
    r4 x * h ≤ 44696 * slack (x+4) h := by
  have a := mul_le_mul_of_nonneg_right (show r4 x ≤ 178784 from min_le_left _ _) nn
  have b := mul_le_mul_of_nonneg_left (show 4 ≤ x+4-h by omega) nn
  rw [mul_comm h 4] at b
  unfold slack
  omega

private theorem marked_entry (x h : ℤ) (hn : 0 ≤ h) (hc : h ≤ x) :
    r4 x * h + fee h ≤ 44696 * slack (x+4) h +
      (if h = 6 then (r4 x - r6 x)*h else 0) := by
  by_cases hm : h = 1 ∨ h = 2 ∨ h = 4 ∨ h = 6
  · rcases hm with rfl|rfl|rfl|rfl <;> simp [slack,fee,r4,r6] <;> omega
  · have h1 : h ≠ 1 := by omega
    have h2 : h ≠ 2 := by omega
    have h4 : h ≠ 4 := by omega
    have h6 : h ≠ 6 := by omega
    simp [fee,h1,h2,h4,h6,ordinary_entry hn hc]

def sixes (B M : Finset (Finset α)) := M.filter (fun T => w B T = 6)

theorem large_slack (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6)
    (cap : ∀ T ∈ extLevel S U 6, w B T ≤ g B U) :
    bare (g B U) + r4 (g B U) * (4*g B U) + bill B M ≤
      scaledCost S B U + (r4 (g B U)-r6 (g B U))*units B (sixes B M) := by
  let x := g B U
  have h : (∑ T ∈ extLevel S U 6, r4 x * w B T) + (∑ T ∈ M, fee (w B T)) ≤
      (∑ T ∈ extLevel S U 6, 44696 * slack (x+4) (w B T)) +
      (∑ T ∈ M, if w B T = 6 then (r4 x - r6 x)*w B T else 0) := by
    rw [← sum_sdiff sub,← sum_sdiff sub (f := fun T => 44696 * slack (x+4) (w B T)),
      add_assoc,add_assoc (∑ T ∈ extLevel S U 6 \ M, 44696 * slack (x+4) (w B T)),
      ← sum_add_distrib, ← sum_add_distrib]
    apply add_le_add
    · apply sum_le_sum
      intro T ht
      have h := (mem_sdiff.mp ht).1
      exact ordinary_entry (w_nonneg L (mem_filter.mp h).1) (cap T h)
    · apply sum_le_sum
      intro T ht
      exact marked_entry _ _ (w_nonneg L (mem_filter.mp (sub ht)).1) (cap T (sub ht))
  rw [← mul_sum,sum_w L,← mul_sum,← sum_filter,← mul_sum] at h
  have b := cost_slack L
  unfold x at h
  unfold bill units sixes
  omega

set_option maxHeartbeats 1000000 in
private theorem large_grid : ∀ i : Fin 10, let x : ℤ := 7+i.val
    183736*((x+5)/5) + 405280 + (r4 x-r6 x)*(if x = 7 then 18 else 4*x) ≤
      bare x + r4 x*(4*x) := by decide

theorem large_range (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6)
    (cap : ∀ T ∈ extLevel S U 6, w B T ≤ g B U)
    (limit : g B U = 7 → units B (sixes B M) ≤ 18)
    (low : 7 ≤ g B U) (high : g B U ≤ 16) (u : ℤ) (groups : 5*u ≤ degree B U) :
    183736*u + bill B M + 405280 ≤ scaledCost S B U := by
  have h := large_slack L M sub cap
  have ub := (units_bounds L (sixes B M) (Finset.Subset.trans (filter_subset _ _) sub)).2
  have nn : 0 ≤ r4 (g B U) - r6 (g B U) := sub_nonneg.mpr (min_le_left _ _)
  have b := mul_le_mul_of_nonneg_left (show units B (sixes B M) ≤
    (if g B U = 7 then 18 else 4*g B U) by split <;> omega) nn
  let i : Fin 10 := ⟨(g B U-7).toNat,by omega⟩
  have ei : 7+(i.val : ℤ) = g B U := by unfold i; simp only; omega
  have grid := large_grid i
  dsimp only at grid
  rw [ei] at grid
  have e : degree B U = g B U + 5 := by unfold g; omega
  omega

/-- A large mark at T has an exceptional five-face elsewhere. -/
def largeMark (_S : Finset α) (B : Finset (Finset α)) (T : Finset α) : Prop :=
  (w B T = 4 ∨ w B T = 6) ∧
  ∃ W ∈ T.powersetCard 5, (w B T = 4 ∧ degree B W = 6) ∨ (w B T = 6 ∧ degree B W = 7)

def replaceBase (W T D : Finset α) := W ∪ (D \ T)

theorem replace_mem {T W D : Finset α} (t : T ∈ S.powersetCard 6)
    (f : W ∈ T.powersetCard 5) (h : D ∈ extLevel S T 7) :
    replaceBase W T D ∈ (extLevel S W 6).erase T ∧
      T ∪ replaceBase W T D = D ∧ replaceBase W T D ⊆ D := by
  obtain ⟨ts,ct⟩ := mem_powersetCard.mp t
  obtain ⟨wt,cw⟩ := mem_powersetCard.mp f
  obtain ⟨hd,td⟩ := mem_filter.mp h
  obtain ⟨ds,cd⟩ := mem_powersetCard.mp hd
  have wd := Finset.Subset.trans wt td
  have eq : T ∪ replaceBase W T D = D := by
    ext x
    simp only [replaceBase,mem_union,mem_sdiff]
    exact ⟨fun hx => hx.elim (fun z => td z) (fun z => z.elim (fun a => wd a) And.left),
      fun hx => by by_cases y : x ∈ T <;> simp [hx,y]⟩
  have sub : replaceBase W T D ⊆ D :=
    union_subset wd (by intro x hx; exact (mem_sdiff.mp hx).1)
  have ne : replaceBase W T D ≠ T := by
    intro e
    rw [e, union_self] at eq
    rw [eq] at ct
    omega
  have disj : Disjoint W (D \ T) := disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 (wt x)
  have c : (replaceBase W T D).card = 6 := by
    rw [replaceBase,card_union_of_disjoint disj,card_sdiff_of_subset td,cd,ct,cw]
  exact ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨Finset.Subset.trans sub ds,c⟩,subset_union_left⟩⟩, eq,sub⟩

theorem degree_anti {D V : Finset α} (B : Finset (Finset α)) (sub : V ⊆ D) :
    degree B D ≤ degree B V := by
  have e : B.filter (D ⊆ ·) ⊆ B.filter (V ⊆ ·) := by
    intro X hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,Finset.Subset.trans sub b⟩
  rw [degree_card,degree_card]
  have q := card_le_card e
  omega

theorem mark_budget (L : Link S B U) {T : Finset α} (ht : T ∈ extLevel S U 6)
    (hm : largeMark S B T) :
    (∑ D ∈ extLevel S T 7, max 0 (degree B D-1)) ≤ w B T - 4 := by
  obtain ⟨_,W,f,h⟩ := hm
  have t := (mem_filter.mp ht).1
  have wsub := Finset.Subset.trans (mem_powersetCard.mp f).1 (mem_powersetCard.mp t).1
  have LW : Link S B W :=
    ⟨L.ground,L.fit,mem_powersetCard.mpr ⟨wsub,(mem_powersetCard.mp f).2⟩,L.cover⟩
  have tw : T ∈ extLevel S W 6 := mem_filter.mpr ⟨t,(mem_powersetCard.mp f).1⟩
  have inj : Set.InjOn (replaceBase W T) ↑(extLevel S T 7) := by
    intro D hD E hE eq
    rw [← (replace_mem t f hD).2.1,← (replace_mem t f hE).2.1,eq]
  have sub : (extLevel S T 7).image (replaceBase W T) ⊆ (extLevel S W 6).erase T := by
    intro V hv
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hv
    exact (replace_mem t f hd).1
  have e := sum_erase_add _ (w B) tw
  rw [sum_w LW,g] at e
  have bound : (∑ V ∈ (extLevel S T 7).image (replaceBase W T), w B V) ≤
      ∑ V ∈ (extLevel S W 6).erase T, w B V :=
    sum_le_sum_of_subset_of_nonneg sub (fun V hv _ => w_nonneg LW (mem_filter.mp (mem_erase.mp hv).2).1)
  rw [sum_image inj] at bound
  refine le_trans ?_ (le_trans bound (by omega))
  apply sum_le_sum
  intro D hd
  obtain ⟨v,_,s⟩ := replace_mem t f hd
  have wd := degree_anti B s
  exact max_le (w_nonneg LW (mem_filter.mp (mem_erase.mp v).2).1) (by rw [w]; omega)

theorem large_cap (L : Link S B U) {T : Finset α} (ht : T ∈ extLevel S U 6)
    (hm : largeMark S B T) {V : Finset α} (hv : V ∈ (extLevel S U 6).erase T) :
    w B V ≤ g B U := by
  obtain ⟨h,a⟩ := coextension L ht hv
  have b : max 0 (degree B (T ∪ V)-1) ≤ ∑ D ∈ extLevel S T 7, max 0 (degree B D-1) :=
    single_le_sum (fun D _ => le_max_left 0 (degree B D-1)) h
  have c := mark_budget L ht hm
  unfold g
  omega

theorem all_cap (L : Link S B U) (low : 6 ≤ g B U) {T : Finset α}
    (ht : T ∈ extLevel S U 6) (hm : largeMark S B T) :
    ∀ V ∈ extLevel S U 6, w B V ≤ g B U := by
  intro V hv
  by_cases eq : V = T
  · subst V
    have := hm.1
    omega
  exact large_cap L ht hm (mem_erase.mpr ⟨eq,hv⟩)

theorem six_count (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6)
    (marks : ∀ T ∈ M, w B T = 6 → largeMark S B T)
    (high : g B U ≤ 7) :
    ((sixes B M).card : ℤ) * (8 - g B U) ≤ 2 + (8 - g B U) := by
  by_cases h : (sixes B M).Nonempty
  · obtain ⟨T,ht⟩ := h
    obtain ⟨m,w6⟩ := mem_filter.mp ht
    have hm := marks T m w6
    let A := (sixes B M).erase T
    have subA : A ⊆ (extLevel S U 6).erase T := by
      intro V hv
      obtain ⟨ne,v⟩ := mem_erase.mp hv
      exact mem_erase.mpr ⟨ne,sub (mem_filter.mp v).1⟩
    have inj : Set.InjOn (fun V => T ∪ V) ↑A :=
      fun _ hv _ hw e => anchor_inj L (sub m) (subA hv) (subA hw) e
    have subD : A.image (fun V => T ∪ V) ⊆ extLevel S T 7 := by
      intro D hD
      obtain ⟨V,hv,rfl⟩ := mem_image.mp hD
      exact (coextension L (sub m) (subA hv)).1
    have a : (∑ D ∈ A.image (fun V => T ∪ V), max 0 (degree B D-1)) ≤
        ∑ D ∈ extLevel S T 7, max 0 (degree B D-1) :=
      sum_le_sum_of_subset_of_nonneg subD fun _ _ _ => le_max_left _ _
    rw [sum_image inj] at a
    have b : (∑ _V ∈ A, (8 - g B U)) ≤ w B T - 4 := by
      refine le_trans ?_ (le_trans a (mark_budget L (sub m) hm))
      apply sum_le_sum
      intro V hv
      have z := (mem_filter.mp (mem_erase.mp hv).2).2
      have k := (coextension L (sub m) (subA hv)).2
      unfold g
      omega
    rw [sum_const,nsmul_eq_mul] at b
    have count : (sixes B M).card = A.card + 1 := (card_erase_add_one ht).symm
    rw [count,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
    omega

theorem large_range_actual (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6)
    (marks : ∀ T ∈ M, w B T = 6 → largeMark S B T)
    (has : ∃ T ∈ M, largeMark S B T)
    (low : 7 ≤ g B U) (high : g B U ≤ 16) (u : ℤ) (groups : 5*u ≤ degree B U) :
    183736*u + bill B M + 405280 ≤ scaledCost S B U := by
  obtain ⟨T,m,z⟩ := has
  refine large_range L M sub (all_cap L (by omega) (sub m) z) ?_ low high u groups
  intro h7
  have c := six_count L M sub marks (by omega)
  rw [h7] at c
  have e : units B (sixes B M) = ∑ _T ∈ sixes B M, (6:ℤ) :=
    sum_congr rfl fun _ h => (mem_filter.mp h).2
  rw [e,sum_const,nsmul_eq_mul]
  omega

/-- Collapse all marks to small excess units, fours and sixes. -/
def small (h : ℤ) : ℤ := if h = 1 ∨ h = 2 then h else 0
def is4 (h : ℤ) : ℤ := if h = 4 then 1 else 0
def is6 (h : ℤ) : ℤ := if h = 6 then 1 else 0

def countBy (B M : Finset (Finset α)) (f : ℤ → ℤ) := ∑ T ∈ M, f (w B T)

def capAt (x c e u : ℤ) :=
  if c+e > 0 ∨ (x = 4 ∧ u > 0) then x else
  if x ≤ 2 then 2*x+1 else if x = 3 then 6 else x+4

def fillSquare (k j : ℤ) := k*j - slack k (j%k)

def raw (x s : ℤ) := 217056*(x*x) + 2456432*x - 178571*s

def testLow (x a c e u : ℤ) : Prop :=
  let k := capAt x c e u
  let s := fillSquare k (4*x-a-4*c-6*e) + 2*a + 16*c + 36*e
  let r := raw x s - 918680*c - (if e = 2 then 545768 else 1407600)*e - 183736*u
  (0 ≤ r + 133875*(s + 4*x - (x+5)*(x+4)) - 272884*a ∨ 0 ≤ r - 68884*a)

def testLowBool (x a c e u : ℤ) : Bool :=
  if (a + 4*c + 6*e ≤ 4*x ∧ a ≠ 1 ∧ 15*u ≤ 4*x ∧
      (x = 4 ∧ u > 0 → e = 0) ∧ (x = 2 → a+c > 0) ∧
      (1 ≤ x ∧ x ≤ 2 → e = 0) ∧ (x = 1 → c = 0) ∧
      (x = 3 → e = 0) ∧ (e > 0 ∧ c+e > 1 → x = 6) ∧
      (x ≤ 3 → c ≤ 1) ∧ (x = 4 ∨ x = 5 → c < x)) then
    let k := capAt x c e u
    let s := fillSquare k (4*x-a-4*c-6*e) + 2*a + 16*c + 36*e
    let r := raw x s - 918680*c - (if e = 2 then 545768 else 1407600)*e - 183736*u
    decide (0 ≤ r + 133875*(s + 4*x - (x+5)*(x+4)) - 272884*a ∨ 0 ≤ r - 68884*a)
  else true

private noncomputable def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1) && scan f n

private theorem lookup {f : ℕ → Bool} {m n : ℕ} (h : scan f n = true)
    (le : m ≤ n) : f m = true := by
  induction n with
  | zero => have : m = 0 := by omega
            subst m
            exact h
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases e : m = n+1
    · rw [e]; exact h.1
    · exact ih h.2 (by omega)

private noncomputable def smallGrid (x : ℕ) : Bool :=
  scan (fun e => scan (fun c => scan (fun u =>
    scan (fun a => testLowBool x a c e u) (4*x-4*c-6*e)) (4*x/15)) (x-(6*e+3)/4)) (min 2 (4*x/6))

set_option maxHeartbeats 3000000 in
theorem grid : scan (fun i => smallGrid (i+1)) 5 = true := by decide +kernel

theorem grid_low (x a c e u : ℤ)
    (hx : 1 ≤ x ∧ x ≤ 6) (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e ∧ e ≤ 2) (hu : 0 ≤ u)
    (sum : a + 4*c + 6*e ≤ 4*x) (one : a ≠ 1) (grp : 15*u ≤ 4*x)
    (u4 : x = 4 → 0 < u → e = 0) (nw : x = 2 → a+c > 0)
    (small6 : x ≤ 3 → e = 0) (small4 : x = 1 → c = 0)
    (mix : 0 < e → 1 < c+e → x = 6)
    (one4 : x ≤ 3 → c ≤ 1) (few4 : x = 4 ∨ x = 5 → c < x) :
    testLow x a c e u := by
  have row := lookup grid (m := (x-1).toNat) (by omega)
  dsimp only [smallGrid] at row
  have ei := lookup row (m := e.toNat) (by omega)
  have ci := lookup ei (m := c.toNat) (by omega)
  have ui := lookup ci (m := u.toNat) (by omega)
  have ai := lookup ui (m := a.toNat) (by omega)
  rw [show (((x-1).toNat+1 : ℕ) : ℤ) = x by omega, Int.toNat_of_nonneg ha,
    Int.toNat_of_nonneg hc, Int.toNat_of_nonneg he.1, Int.toNat_of_nonneg hu] at ai
  unfold testLowBool at ai
  rw [ite_eq_left (by omega)] at ai
  unfold testLow
  exact of_decide_eq_true ai

theorem fill_square (L : Link S B U) (A : Finset (Finset α)) (sub : A ⊆ extLevel S U 6)
    (m : ℤ) (pos : 0 < m) (cap : ∀ V ∈ A, w B V ≤ m) :
    (∑ V ∈ A, w B V * w B V) ≤ fillSquare m (units B A) := by
  have h := fill_le A (w B) m pos (fun V hv =>
    ⟨w_nonneg L (mem_filter.mp (sub hv)).1,cap V hv⟩)
  have e : (∑ V ∈ A, slack m (w B V)) =
      m*units B A - ∑ V ∈ A, w B V * w B V := by
    rw [units,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun V _ => by rw [slack,mul_sub,mul_comm m]
  rw [e] at h
  unfold fillSquare units
  unfold units at h
  omega

def refund (h : ℤ) := if h = 1 ∨ h = 2 then 68000 * ((h+1)*h) else 0

private theorem mark_split (h : ℤ) (ok : h = 1 ∨ h = 2 ∨ h = 4 ∨ h = 6) :
    h = small h + 4*is4 h + 6*is6 h ∧
    h*h ≤ 2*small h + 16*is4 h + 36*is6 h ∧
    fee h ≤ 272884*small h + 918680*is4 h + 1407600*is6 h ∧
    178571*(h*h)+fee h-refund h ≤ (178571*2+68884)*small h +
      (178571*16+918680)*is4 h + (178571*36+1407600)*is6 h := by
  rcases ok with rfl|rfl|rfl|rfl <;> decide

theorem mark_summary (B M : Finset (Finset α))
    (allowed : ∀ T ∈ M, w B T = 1 ∨ w B T = 2 ∨ w B T = 4 ∨ w B T = 6) :
    let a := countBy B M small
    let c := countBy B M is4
    let e := countBy B M is6
    let s := ∑ T ∈ M, w B T * w B T
    units B M = a+4*c+6*e ∧ s ≤ 2*a+16*c+36*e ∧
    bill B M ≤ 272884*a + 918680*c + 1407600*e ∧
    178571*s + bill B M - countBy B M refund ≤
      178571*(2*a+16*c+36*e) + 68884*a + 918680*c + 1407600*e := by
  dsimp only [countBy,units,bill]
  have h1 := sum_congr (show M=M from rfl) fun T h => (mark_split _ (allowed T h)).1
  have h2 := sum_le_sum fun T h => (mark_split _ (allowed T h)).2.1
  have h3 := sum_le_sum fun T h => (mark_split _ (allowed T h)).2.2.1
  have h4 := sum_le_sum fun T h => (mark_split _ (allowed T h)).2.2.2
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at h1 h2 h3 h4
  exact ⟨h1,h2,h3,by omega⟩

def smallSet (B M : Finset (Finset α)) := M.filter (fun T => w B T = 1 ∨ w B T = 2)

theorem pair_repl (B : Finset (Finset α)) (T : Finset α) :
    degree B T * (degree B T - 1) =
      ∑ X ∈ B, ∑ Y ∈ B, if X ≠ Y ∧ T ⊆ X ∩ Y then 1 else 0 := by
  rw [mul_sub,mul_one,mass2]
  unfold degree mass
  rw [sum_sigma,← sum_sub_distrib]
  apply sum_congr rfl
  intro X hx
  rw [← sum_erase_add _ _ hx, ← sum_erase_add _ (fun Y =>
    if X ≠ Y ∧ T ⊆ X ∩ Y then (1:ℤ) else 0) hx]
  simp only [inter_self,id_eq,ne_eq,not_true_eq_false,false_and,ite_false,add_zero,add_sub_cancel_right]
  apply sum_congr rfl
  intro Y hy
  simp [Ne.symm (mem_erase.mp hy).1]

def partners (B M : Finset (Finset α)) : Prop :=
  ∀ T ∈ smallSet B M, ∃ V ∈ smallSet B M, V ≠ T ∧
    B.filter (T ⊆ ·) = B.filter (V ⊆ ·)

theorem small_refund (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6)
    (paired : partners B M) :
    countBy B M refund ≤ 136000*n B U 2 + 267750*n B U 3 := by
  have eq : countBy B M refund = 68000 * ∑ T ∈ smallSet B M, degree B T * (degree B T - 1) := by
    rw [countBy,mul_sum,smallSet,sum_filter]
    apply sum_congr rfl
    intro T _
    simp [refund,w]
    rfl
  rw [eq]
  simp only [pair_repl]
  rw [sum_comm]
  unfold n localPairs
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro X hx
  rw [sum_comm]
  apply sum_le_sum
  intro Y hy
  by_cases xy : X = Y
  · subst Y
    simp [(mem_powersetCard.mp (L.fit hx)).2]
  simp only [xy,ne_eq,not_false_eq_true,true_and]
  rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  let F := (smallSet B M).filter (· ⊆ X ∩ Y)
  by_cases hf : F.Nonempty
  · obtain ⟨T,ht⟩ := hf
    obtain ⟨tm,ti⟩ := mem_filter.mp ht
    obtain ⟨V,vm,ne,same⟩ := paired T tm
    have vx : V ⊆ X := by
      have h : X ∈ B.filter (T ⊆ ·) := mem_filter.mpr ⟨hx, Finset.Subset.trans ti inter_subset_left⟩
      rw [same] at h
      exact (mem_filter.mp h).2
    have vy : V ⊆ Y := by
      have h : Y ∈ B.filter (T ⊆ ·) := mem_filter.mpr ⟨hy, Finset.Subset.trans ti inter_subset_right⟩
      rw [same] at h
      exact (mem_filter.mp h).2
    have low : ({V,T} : Finset (Finset α)) ⊆ F := by
      intro D hd
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl
      · exact mem_filter.mpr ⟨vm,fun _ h => mem_inter.mpr ⟨vx h,vy h⟩⟩
      · exact ht
    have count := card_le_card low
    rw [card_insert_of_notMem (by simpa using ne),card_singleton] at count
    have subF : F ⊆ extLevel (X ∩ Y) U 6 := by
      intro D hd
      obtain ⟨dm,di⟩ := mem_filter.mp hd
      obtain ⟨ds,du⟩ := mem_filter.mp (sub (mem_filter.mp dm).1)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨di,(mem_powersetCard.mp ds).2⟩,du⟩
    have high := card_le_card subF
    have ui := Finset.Subset.trans (mem_filter.mp (sub (mem_filter.mp tm).1)).2 ti
    have cu := (mem_powersetCard.mp L.face).2
    rw [extLevel,card_filter_powersetCard_subset U (X ∩ Y) 6 ui (by omega),cu,
      show 6-5 = 1 by decide,Nat.choose_one_right] at high
    have top : (X ∩ Y).card < 9 := by
      by_contra! h
      have cx := (mem_powersetCard.mp (L.fit hx)).2
      have cy := (mem_powersetCard.mp (L.fit hy)).2
      have ex : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
      have ey : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact xy (ex.symm.trans ey)
    unfold F at high count
    rcases (show (X ∩ Y).card = 7 ∨ (X ∩ Y).card = 8 by omega) with k|k
    · rw [ite_eq_left (show U ⊆ X ∩ Y ∧ (X ∩ Y).card = 5 + 2 from ⟨ui,k⟩),
        ite_eq_right (show ¬ (U ⊆ X ∩ Y ∧ (X ∩ Y).card = 5+3) by omega)]
      omega
    · rw [ite_eq_right (show ¬ (U ⊆ X ∩ Y ∧ (X ∩ Y).card = 5+2) by omega),
        ite_eq_left (show U ⊆ X ∩ Y ∧ (X ∩ Y).card = 5 + 3 from ⟨ui,k⟩)]
      omega
  · have e := not_nonempty_iff_eq_empty.mp hf
    unfold F at e
    rw [e,card_empty,Nat.cast_zero,mul_zero]
    split <;> split <;> decide

theorem apply_low (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6)
    (allowed : ∀ T ∈ M, w B T = 1 ∨ w B T = 2 ∨ w B T = 4 ∨ w B T = 6)
    (paired : partners B M) (u : ℤ) (x a c e : ℤ)
    (hx : g B U = x) (ha : countBy B M small = a)
    (hc : countBy B M is4 = c) (he : countBy B M is6 = e)
    (pos : 0 < capAt x c e u)
    (cap : ∀ V ∈ extLevel S U 6 \ M, w B V ≤ capAt x c e u)
    (test : testLow x a c e u) :
    183736*u + bill B M - (if e = 2 then 861832*e else 0) ≤ scaledCost S B U := by
  have summary := mark_summary B M allowed
  dsimp only at summary
  rw [ha,hc,he] at summary
  have r := small_refund L M sub paired
  have f := fill_square L _ sdiff_subset _ pos cap
  have t : units B (extLevel S U 6 \ M) = 4*x-a-4*c-6*e := by
    have eq := sum_sdiff sub (f:=w B)
    rw [sum_w L,hx] at eq
    unfold units at *
    omega
  rw [t] at f
  have sq : localSquare S B U = (∑ V ∈ extLevel S U 6 \ M, w B V*w B V) +
      ∑ V ∈ M, w B V*w B V := (sum_sdiff sub).symm
  have q : P B U = (x+5)*(x+4) := by
    rw [P,show degree B U = x+5 by unfold g at hx; omega,show x+5-1=x+4 by omega]
  have o := overlap_bound L
  rw [I,q,hx,base] at o
  have d : scaledCost S B U = raw x (localSquare S B U) +
        136000*n B U 2 + 267750*n B U 3 := by
    rw [← hx]
    rfl
  unfold testLow at test
  dsimp only [raw] at test d
  by_cases z : e = 2
  · rw [ite_eq_left z] at test ⊢
    omega
  · rw [ite_eq_right z] at test ⊢
    omega

def fours (B M : Finset (Finset α)) := M.filter (fun T => w B T = 4)

theorem four_count (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6)
    (marks : ∀ T ∈ M, w B T = 4 → largeMark S B T) :
    20 * ((fours B M).card : ℤ) ≤ P B U := by
  let A := fours B M
  have lhs : 20 * (A.card : ℤ) = ∑ T ∈ A, degree B T * (degree B T - 1) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro T ht
    have v := (mem_filter.mp ht).2
    rw [show degree B T = 5 by unfold w at v; omega]
    decide
  rw [lhs,P,pair_repl]
  simp only [pair_repl]
  rw [sum_comm]
  apply sum_le_sum
  intro X hx
  rw [sum_comm]
  apply sum_le_sum
  intro Y hy
  by_cases eq : X = Y
  · simp [eq]
  simp only [ne_eq,eq,not_false_eq_true,true_and]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  let F := A.filter (· ⊆ X ∩ Y)
  by_cases hf : F.Nonempty
  · obtain ⟨T,ht⟩ := hf
    obtain ⟨at',ti⟩ := mem_filter.mp ht
    obtain ⟨tm,wt⟩ := mem_filter.mp at'
    have ui := Finset.Subset.trans (mem_filter.mp (sub tm)).2 ti
    rw [ite_eq_left ui]
    have s : F ⊆ {T} := by
      intro V hv
      obtain ⟨vm,vi⟩ := mem_filter.mp hv
      rw [mem_singleton]
      by_contra ne
      have h := coextension L (sub tm) (mem_erase.mpr ⟨ne,sub (mem_filter.mp vm).1⟩)
      have cost := mark_budget L (sub tm) (marks T tm wt)
      have q : max 0 (degree B (T ∪ V)-1) ≤ ∑ D ∈ extLevel S T 7, max 0 (degree B D-1) :=
        single_le_sum (fun D _ => le_max_left 0 (degree B D-1)) h.1
      have both := union_subset ti vi
      have inc : ({X,Y} : Finset (Finset α)) ⊆ B.filter (T ∪ V ⊆ ·) := by
        intro Z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact mem_filter.mpr ⟨hx,Finset.Subset.trans both inter_subset_left⟩
        · exact mem_filter.mpr ⟨hy,Finset.Subset.trans both inter_subset_right⟩
      have b := card_le_card inc
      rw [card_insert_of_notMem (by simpa using eq),card_singleton] at b
      rw [degree_card] at q
      omega
    have b := card_le_card s
    rw [card_singleton] at b
    unfold F at b
    omega
  · have e := not_nonempty_iff_eq_empty.mp hf
    unfold F at e
    rw [e,card_empty,Nat.cast_zero]
    split <;> decide

theorem no_lone (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6)
    (paired : partners B M) : units B (smallSet B M) ≠ 1 := by
  by_cases h : (smallSet B M).Nonempty
  · obtain ⟨T,ht⟩ := h
    obtain ⟨V,hv,ne,_⟩ := paired T ht
    have sub' : ({V,T} : Finset (Finset α)) ⊆ smallSet B M := by
      intro A ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> assumption
    have b : (∑ D ∈ ({V,T} : Finset (Finset α)), w B D) ≤ units B (smallSet B M) :=
      sum_le_sum_of_subset_of_nonneg sub' (fun D hd _ =>
        w_nonneg L (mem_filter.mp (sub (mem_filter.mp hd).1)).1)
    rw [sum_insert (by simpa using ne),sum_singleton] at b
    have t := (mem_filter.mp ht).2
    have v := (mem_filter.mp hv).2
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,units,sum_empty]
    decide

theorem counters (B M : Finset (Finset α)) :
    countBy B M small = units B (smallSet B M) ∧
    countBy B M is4 = ((fours B M).card : ℤ) ∧
    countBy B M is6 = ((sixes B M).card : ℤ) := by
  constructor
  · rw [units,smallSet,sum_filter]
    rfl
  constructor
  · unfold countBy is4
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  · unfold countBy is6
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl

theorem group_cap (L : Link S B U)
    (h : 5 ≤ ((extLevel S U 6).filter (fun V => 3 ≤ w B V)).card)
    {T : Finset α} (ht : T ∈ extLevel S U 6) : w B T + 12 ≤ 4*g B U := by
  let D := (extLevel S U 6).filter (fun V => 3 ≤ w B V)
  have c : 4 ≤ (D.erase T).card := by
    change 5 ≤ D.card at h
    by_cases z : T ∈ D
    · rw [card_erase_of_mem z]; omega
    · rw [erase_eq_of_notMem z]; omega
  have s : D.erase T ⊆ (extLevel S U 6).erase T := by
    intro V hv
    obtain ⟨ne,hm⟩ := mem_erase.mp hv
    exact mem_erase.mpr ⟨ne,(mem_filter.mp hm).1⟩
  have b : (∑ _V ∈ D.erase T, (3:ℤ)) ≤ ∑ V ∈ (extLevel S U 6).erase T, w B V := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg s (fun V hv _ =>
      w_nonneg L (mem_filter.mp (mem_erase.mp hv).2).1))
    exact sum_le_sum fun V hv => (mem_filter.mp (mem_erase.mp hv).2).2
  rw [sum_const,nsmul_eq_mul] at b
  have e := sum_erase_add _ (w B) ht
  rw [sum_w L] at e
  omega

structure Marked (S : Finset α) (B M : Finset (Finset α)) (U : Finset α) (u : ℤ) : Prop where
  sub : M ⊆ extLevel S U 6
  allowed : ∀ T ∈ M, w B T = 1 ∨ w B T = 2 ∨ w B T = 4 ∨ w B T = 6
  paired : partners B M
  large : ∀ T ∈ M, w B T = 4 ∨ w B T = 6 → largeMark S B T
  zero : 0 ≤ u
  groups : 5*u ≤ degree B U
  spent : 15*u ≤ 4*g B U
  high : 0 < u → 5 ≤ ((extLevel S U 6).filter (fun V => 3 ≤ w B V)).card

theorem marked_cap {M : Finset (Finset α)} {u : ℤ} (L : Link S B U) (m : Marked S B M U u)
    (ordinary : ∀ V ∈ extLevel S U 6,
      (g B U = 1 → w B V ≤ 3) ∧ (g B U = 2 → w B V ≤ 5) ∧ (g B U = 3 → w B V ≤ 6)) :
    ∀ V ∈ extLevel S U 6 \ M, w B V ≤ capAt (g B U) ((fours B M).card) ((sixes B M).card) u := by
  intro V hv
  obtain ⟨v,ne⟩ := mem_sdiff.mp hv
  have nn := g_nonneg L
  unfold capAt
  split
  next h =>
    rcases h with h|h
    · have ex : ∃ T ∈ M, w B T = 4 ∨ w B T = 6 := by
        by_cases a : 0 < (fours B M).card
        · obtain ⟨T,ht⟩ := card_pos.mp a
          obtain ⟨t,e⟩ := mem_filter.mp ht
          exact ⟨T,t,Or.inl e⟩
        · obtain ⟨T,ht⟩ := card_pos.mp (show 0 < (sixes B M).card by omega)
          obtain ⟨t,e⟩ := mem_filter.mp ht
          exact ⟨T,t,Or.inr e⟩
      obtain ⟨T,t,e⟩ := ex
      exact large_cap L (m.sub t) (m.large T t e)
        (mem_erase.mpr ⟨fun eq => ne (eq.symm ▸ t),v⟩)
    · have b := group_cap L (m.high h.2) v
      omega
  next =>
    have o := ordinary V v
    have mx := w_le B (mem_filter.mp v).2
    have d : degree B U = g B U + 5 := by unfold g; omega
    have c := sum_cap L v
    split <;> omega

theorem two_large {M : Finset (Finset α)} {u : ℤ} (L : Link S B U) (m : Marked S B M U u)
    (V : Finset α) (v : V ∈ M)
    (many : 1 < (fours B M).card + (sixes B M).card) : w B V ≤ g B U := by
  by_cases ex : ∃ T ∈ M, (w B T = 4 ∨ w B T = 6) ∧ T ≠ V
  · obtain ⟨T,t,h,n⟩ := ex
    exact large_cap L (m.sub t) (m.large T t h) (mem_erase.mpr ⟨Ne.symm n,m.sub v⟩)
  · have c : fours B M ⊆ {V} := by
      intro T t
      obtain ⟨a,b⟩ := mem_filter.mp t
      exact mem_singleton.mpr (by by_contra ne; exact ex ⟨T,a,Or.inl b,ne⟩)
    have e : sixes B M ⊆ {V} := by
      intro T t
      obtain ⟨a,b⟩ := mem_filter.mp t
      exact mem_singleton.mpr (by by_contra ne; exact ex ⟨T,a,Or.inr b,ne⟩)
    have b := card_le_card c
    have d := card_le_card e
    rw [card_singleton] at b d
    obtain ⟨X,tx⟩ := card_pos.mp (show 0 < (fours B M).card by omega)
    obtain ⟨Y,ty⟩ := card_pos.mp (show 0 < (sixes B M).card by omega)
    have eq := (mem_singleton.mp (c tx)).trans (mem_singleton.mp (e ty)).symm
    have f := (mem_filter.mp tx).2
    rw [eq] at f
    have s := (mem_filter.mp ty).2
    omega

theorem marked_low {M : Finset (Finset α)} {u : ℤ} (L : Link S B U) (m : Marked S B M U u)
    (lo : 1 ≤ g B U) (hi : g B U ≤ 6)
    (ordinary : ∀ V ∈ extLevel S U 6,
      (g B U = 1 → w B V ≤ 3) ∧ (g B U = 2 → w B V ≤ 5) ∧ (g B U = 3 → w B V ≤ 6))
    (noSixAtThree : g B U = 3 → (sixes B M).card = 0) :
    183736*u + bill B M - (if (sixes B M).card = 2 then 1723664 else 0) ≤ scaledCost S B U := by
  have small6 : g B U ≤ 3 → ((sixes B M).card : ℤ) = 0 := by
    intro h
    by_contra ne
    obtain ⟨T,t⟩ := card_pos.mp (show 0 < (sixes B M).card by omega)
    obtain ⟨tm,wt⟩ := mem_filter.mp t
    have q := ordinary T (m.sub tm)
    omega
  have small4 : g B U = 1 → ((fours B M).card : ℤ) = 0 := by
    intro h
    by_contra ne
    obtain ⟨T,t⟩ := card_pos.mp (show 0 < (fours B M).card by omega)
    obtain ⟨tm,wt⟩ := mem_filter.mp t
    have q := ordinary T (m.sub tm)
    omega
  have one4 : g B U ≤ 3 → ((fours B M).card : ℤ) ≤ 1 := by
    intro h
    by_contra ne
    obtain ⟨T,t⟩ := card_pos.mp (show 0 < (fours B M).card by omega)
    obtain ⟨tm,wt⟩ := mem_filter.mp t
    have q := two_large L m T tm (by omega)
    omega
  have mix : 0 < ((sixes B M).card : ℤ) → 1 < ((fours B M).card : ℤ) +
      (sixes B M).card → g B U = 6 := by
    intro h j
    obtain ⟨T,t⟩ := card_pos.mp (show 0 < (sixes B M).card by omega)
    obtain ⟨tm,wt⟩ := mem_filter.mp t
    have q := two_large L m T tm (by omega)
    omega
  have few4 : g B U = 4 ∨ g B U = 5 → ((fours B M).card : ℤ) < g B U := by
    intro h
    have c := four_count L M m.sub (fun T t b => m.large T t (Or.inl b))
    rw [P,show degree B U = g B U + 5 by unfold g; omega] at c
    rcases h with h|h <;> rw [h] at c <;> omega
  have e2 : ((sixes B M).card : ℤ) ≤ 2 := by
    by_contra ne
    have h := mix (by omega) (by omega)
    have six := six_count L M m.sub (fun T t b => m.large T t (Or.inr b)) (by omega)
    rw [h] at six
    omega
  have ez : g B U = 4 → 0 < u → ((sixes B M).card : ℤ) = 0 := by
    intro h hu
    by_contra ne
    obtain ⟨T,t⟩ := card_pos.mp (show 0 < (sixes B M).card by omega)
    obtain ⟨tm,wt⟩ := mem_filter.mp t
    have c := group_cap L (m.high hu) (m.sub tm)
    omega
  obtain ⟨a,c,e⟩ := counters B M
  have nn := units_bounds L (smallSet B M) (Finset.Subset.trans (filter_subset _ _) m.sub)
  have q := mark_summary B M m.allowed
  dsimp only at q
  rw [a,c,e] at q
  have nonneg := m.zero
  have limit := m.spent
  have ub := units_bounds L M m.sub
  have pos : 0 < capAt (g B U) ((fours B M).card) ((sixes B M).card) u := by
    unfold capAt
    split <;> omega
  by_cases z : g B U = 2 ∧ units B (smallSet B M) + ((fours B M).card : ℤ) = 0
  · have h := (seven_ordinary L z.1 (fun V v => by have := ordinary V v; omega)).2
    have zero := small6 (by omega)
    split <;> omega
  have t := grid_low (g B U) (units B (smallSet B M)) (fours B M).card (sixes B M).card u
    ⟨lo,hi⟩ nn.1 (by omega) ⟨by omega,e2⟩ nonneg (by omega) (no_lone L M m.sub m.paired)
    limit ez (by omega) small6 small4 mix one4 few4
  have b := apply_low L M m.sub m.allowed m.paired u _ _ _ _ rfl a c e pos
    (marked_cap L m ordinary) t
  split <;> split at b <;> omega

def slope (x : ℤ) : ℤ := if x < 31 then 0 else if x < 34 then 49999 else
  if x < 37 then 82378 else if x < 39 then 92328 else if x < 42 then 112167 else
  if x < 46 then 129555 else if x < 53 then 162323 else if x < 70 then 205529 else
  if x < 100 then 236295 else if x < 180 then 274229 else (327190 : ℤ)

def intercept (x : ℤ) : ℤ := if x < 31 then 0 else if x < 34 then -1523286 else
  if x < 37 then -2640570 else if x < 39 then -3008012 else if x < 42 then -3776125 else
  if x < 46 then -4496882 else if x < 53 then -6018661 else if x < 70 then -8285878 else
  if x < 100 then -10320667 else if x < 180 then -13261495 else (-19031881 : ℤ)

def old (x : ℤ) := (136000 * (x*(slope x*x + intercept x))) / 1000000

def rate (x : ℤ) : ℤ := if x < 31 then 0 else if x < 34 then 40 else
  if x < 37 then 66 else if x < 39 then 74 else if x < 42 then 90 else
  if x < 46 then 104 else if x < 53 then 130 else if x < 70 then 165 else
  if x < 100 then 190 else if x < 180 then 220 else (260 : ℤ)

def Ccredit (x j : ℤ) : ℤ :=
  let cost := fun (c s z : ℤ) => 100000*(c-s*(x+5-j))-1011*z*rate x*x
  if j = 13 then cost 2988 114 0 else
  if j = 14 then cost 8577 276 20 else
  if j = 15 then cost 15545 435 53 else
  if j = 16 then cost 20752 508 69 else
  if j = 17 then cost 28393 663 80 else 0


def price (x j : ℤ) := 17 * Ccredit x j / 12500

def edgePrice (x : ℤ) :=
  min 0 (min (price x 13 / 156) (min (price x 14 / 182)
    (min (price x 15 / 210) (min (price x 16 / 240) (price x 17 / 272)))))

theorem price_floor (x j : ℤ) (a : 13 ≤ j) (b : j ≤ 17) :
    edgePrice x * (j*(j-1)) ≤ price x j := by
  have cs : j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := by omega
  unfold edgePrice
  rcases cs with rfl|rfl|rfl|rfl|rfl <;> omega

def PM (x : ℤ) := (x+5)*(x+4)
def upper17 (x : ℤ) := 2*PM x + 240*(x+5)
def fixCredit (x : ℤ) := old x + edgePrice x * upper17 x / 17
def H (x v : ℤ) := base x - 221142*PM x - 46821*v
def penalty (B : Finset (Finset α)) (U : Finset α) := 221142*n B U 0+42571*n B U 1
def balance (S : Finset α) (B : Finset (Finset α)) (U : Finset α) :=
  scaledCost S B U + old (g B U) + ∑ D ∈ near S B U, price (g B U) (degree B D)

theorem effective (L : Link S B U) :
    scaledCost S B U + fixCredit (g B U) +
      (∑ D ∈ near S B U, max 0 (price (g B U) (degree B D))) ≤ balance S B U := by
  have k := K_bound L (price (g B U)) (edgePrice (g B U)) (min_le_left _ _) (price_floor _)
  have d : degree B U = g B U + 5 := by unfold g; omega
  rw [P,d,show g B U + 5 - 1 = g B U + 4 by omega] at k
  unfold fixCredit upper17 PM balance
  omega

def Tfee (x : ℤ) := 183736*((x+5)/5)

set_option maxHeartbeats 2500000 in
theorem midTail_grid : scan (fun i =>
    let x : ℤ := i+62
    decide (17*(Tfee x + 7480000) ≤
      17*(H x 0 + fixCredit x) - 46821*upper17 x)) 117 = true := by decide +kernel

theorem midTail (L : Link S B U) (lo : 62 ≤ g B U) (hi : g B U ≤ 179)
    (u : ℤ) (groups : 5*u ≤ degree B U) :
    183736*u + penalty B U + 7480000 ≤ balance S B U := by
  have grid := lookup midTail_grid (m:=(g B U - 62).toNat) (by omega)
  have c := of_decide_eq_true grid
  rw [show ((g B U-62).toNat : ℤ)+62 = g B U by omega] at c
  have f := effective L
  have nn : 0 ≤ ∑ D ∈ near S B U, max 0 (price (g B U) (degree B D)) :=
    sum_nonneg fun D _ => le_max_left _ _
  have r := rank_cost L
  have d : degree B U = g B U + 5 := by unfold g; omega
  rw [P,d,show g B U + 5 - 1 = g B U + 4 by omega] at r
  unfold H upper17 Tfee PM at c
  unfold penalty
  have dg : u ≤ (g B U + 5)/5 := by omega
  omega

/-- The residual link as actual four-sets. Delete U only from blocks containing U. -/
def src (B : Finset (Finset α)) (U : Finset α) := B.filter (U ⊆ ·)
def res (B : Finset (Finset α)) (U : Finset α) := (src B U).image (· \ U)
def support (S : Finset α) (B M : Finset (Finset α)) (U : Finset α) :=
  (S \ U).filter (fun x => insert x U ∈ smallSet B M)

theorem proj_inj (B : Finset (Finset α)) (U : Finset α) :
    Set.InjOn (· \ U) ↑(src B U) := by
  intro X hx Y hy eq
  change X \ U = Y \ U at eq
  rw [← sdiff_union_of_subset (mem_filter.mp hx).2,eq,sdiff_union_of_subset (mem_filter.mp hy).2]

theorem res_card (B : Finset (Finset α)) (U : Finset α) :
    ((res B U).card : ℤ) = degree B U := by
  rw [res,card_image_of_injOn (proj_inj B U), degree_card]
  rfl

theorem res_fit (L : Link S B U) : ∀ X ∈ res B U, X ⊆ S \ U ∧ X.card = 4 := by
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨b,s⟩ := mem_filter.mp hy
  obtain ⟨ys,cy⟩ := mem_powersetCard.mp (L.fit b)
  refine ⟨fun x h => mem_sdiff.mpr ⟨ys (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩,?_⟩
  rw [card_sdiff_of_subset s,cy,(mem_powersetCard.mp L.face).2]

theorem res_pairs (L : Link S B U) (i : ℕ) :
    (∑ X ∈ res B U, ∑ Y ∈ res B U, if (X ∩ Y).card = i then (1:ℤ) else 0) =
      n B U i := by
  rw [res,sum_image (proj_inj B U)]
  simp only [sum_image (proj_inj B U)]
  simp only [src,sum_filter,n,localPairs]
  apply sum_congr rfl
  intro X _
  by_cases x : U ⊆ X
  · rw [ite_eq_left x]
    apply sum_congr rfl
    intro Y _
    by_cases y : U ⊆ Y
    · have both : U ⊆ X ∩ Y := fun _ h => mem_inter.mpr ⟨x h, y h⟩
      have cut : (X \ U) ∩ (Y \ U) = (X ∩ Y) \ U := by ext t; simp; tauto
      have c := card_le_card both
      have cu := (mem_powersetCard.mp L.face).2
      rw [ite_eq_left y,cut,card_sdiff_of_subset both]
      simp only [both,true_and]
      by_cases h : (X ∩ Y).card - U.card = i
      · rw [ite_eq_left h,ite_eq_left (by omega)]
      · rw [ite_eq_right h,ite_eq_right (by omega)]
    · have bad : ¬ U ⊆ X ∩ Y := fun h => y (Finset.Subset.trans h inter_subset_right)
      simp [bad,y]
  · rw [ite_eq_right x]
    symm
    apply sum_eq_zero
    intro Y _
    exact ite_eq_right fun h => x (Finset.Subset.trans h.1 inter_subset_left)

theorem res_through {T : Finset α} (B : Finset (Finset α)) (h : T ⊆ S \ U) :
    (res B U).filter (T ⊆ ·) = (src B (U ∪ T)).image (· \ U) := by
  ext X
  simp only [res,mem_filter,mem_image,src]
  constructor
  · rintro ⟨⟨Y,⟨b,u⟩,rfl⟩,t⟩
    exact ⟨Y,⟨b,union_subset u (fun _ z => (mem_sdiff.mp (t z)).1)⟩,rfl⟩
  · rintro ⟨Y,⟨b,u⟩,rfl⟩
    exact ⟨⟨Y,⟨b,Finset.Subset.trans subset_union_left u⟩,rfl⟩,fun _ z =>
      mem_sdiff.mpr ⟨u (mem_union.mpr (Or.inr z)), (mem_sdiff.mp (h z)).2⟩⟩

theorem res_degree {T : Finset α} (B : Finset (Finset α)) (h : T ⊆ S \ U) :
    (((res B U).filter (T ⊆ ·)).card : ℤ) = degree B (U ∪ T) := by
  have sub : src B (U ∪ T) ⊆ src B U := fun _ hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, Finset.Subset.trans subset_union_left (mem_filter.mp hx).2⟩
  have inj : Set.InjOn (· \ U) ↑(src B (U ∪ T)) :=
    fun _ a _ b e => proj_inj B U (sub a) (sub b) e
  rw [res_through B h,card_image_of_injOn inj,degree_card]
  rfl

theorem res_ext (L : Link S B U) {T : Finset α} {i : ℕ} (h : T ∈ (S \ U).powersetCard i) :
    U ∪ T ∈ extLevel S U (5+i) := by
  obtain ⟨ts,ct⟩ := mem_powersetCard.mp h
  obtain ⟨us,cu⟩ := mem_powersetCard.mp L.face
  have dis : Disjoint U T := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (ts b)).2 a
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset us (fun _ x => (mem_sdiff.mp (ts x)).1),
    by rw [card_union_of_disjoint dis,cu,ct]⟩,subset_union_left⟩

/- The local arithmetic uses the same bounds as the walk argument.
   The equalities tableR and tableStar below identify both definitions. -/

/-- 67 rows, 18 columns, 12 bits per cell. Only the inequalities checked
    below are needed; the data are not assumed optimal. -/
private def cells : ℕ := 1105797200994246243669196130776622033968861928823026123428830084936019834655448577075992117730724600432670900775691113305478251022309172705152368372621316822360991512868993799794995391164700482080526331811847191421260813140130145766555809152840128774189722809147539318103144552280173010201106658512741944986147532231385123648273711535183255653811890202049403563710659688064548010488662571640918900893254476850353128762276318237747280315377244246173018468576580332076070652721258497449764232811730520574123689680710964602441230459761067659526879117289582878248787653206364568005151901350294519613437150171441900490419340500474280690539019196638684548260207346331066584687615083137847176338209489301149574117429738412889728602337485886785387263740504880357054283825674478119788406070948530951450153535009307845230061992210006025746964365435338068608846589269530967197969578620274177976228908281951083075839139256988893425099119375159239871821151589077798792154262985867535341407441151723819444991216021183848370742743682071512656678105566345654119177444109935291204231966530250508815149979709930247583841243946320809876929674623565104110412127449797209615531093391126622445959921917793465660365248706284518120230107862968727325491426996576604111954310950561570613035432980657915084317346947875006956406854516383849549614392667875294904099055426791662375614157758789932352849397886998832243833472816899479185217532652646989359292880986761468343677263978228055251438018252659686541346467764627236664218617369639055680948651785878465897915114743555100715627282843157828481046650624625720303200971353812180513473461715275046108050390366715509005209202880928291859244750387630838017926591394345731088218472091066137050100835252209260510468413052488838583124403551482039371115455853139134406623342443934500011945666403810451531953486071198167935296315734379083888063200003166838549057842180906514926041737016284063667799265093493308263538635813300704933552714554128423539228372784112786524082630670653801303550307465037820083210322421118181109125846259671087129368297916274485268746603928220331274598255346468839476537651967053021580692402872847558322640644675105098616017806881676694591956911483062819177504465678005862147365398331903081711847439279830590070450027764387668457280120502698617663381831947741361511469282034497997574256375227382494380893900633827839731169168916121844748442363761954415951239253772883220454571833801328605409791116892171601622501617626854282097865863861754578790732169163889093129313417428653799475235114467608912218359826213931827284236926775924405894566696510522235808389499216348163807916064259722895037483627835660601712118216151257507215528251310734171984049666201638508803251367357600646148211714201426848733227035295870734057069710548415339456713168386028035005756407147298988332807026756091752683393838171326298595897325583918186922838931372027291611991584252801911975778666447856201247930158069102162449124622451990528395053046070872808636191479720709376924504584894351434338105729617744698416654531001191704093171431983689691618198210929461040188856645025461870518458901309387774966127479024696992500934434133335038735798720933515163875783864208118262628210476653447551885504317352996098951253859108053004775608720217602869147869479780123513586511756500578982949113127522786055005047427552957002760812588454105971428483561495601654572896187374084994766132679365899345118930311036980982128203073615074000324871400506888128944281706727217187015249067318677089828109169443863065074328047357179791412715840275014696412423152852004418243833157811998797889421044273370489720993117861168475214249736436508621433053054533705605917537898099288156895001068035713441754801987084695919931462567676731666818731894647475055434919283717588920462030873806720800374369734726079896742024812124284889512343291809218815724588258073407981479333528920016692257232539877470715132013168936023448401106386045407172449892907340153064274186068313704008305384245368313081688600442868964539377629411689708866741884138684598285684135318818143059304706023021665178887680159266565185950271637523929683405894019295482650943073395345625548491176909529052198058067287598862345694797802949488100303456085471861106457702945606824245475562970373635898890980996440273240059960254612277293604732852703541960023765500072656722134615906295335940523844020146848923648

def R (d t : ℕ) : ℕ := (cells >>> (12 * (18*d+t))) % 4096

def star (d : ℕ) : ℕ :=
  if d < 34 then R d 17 else    max (R d 16) (272+4*(d-17)+max (R (d-17) 16) (R (d-17) 17 - 60))

def groupEdge (d u : ℕ) : ℤ :=
  (star (d-5*u) : ℤ) + 4*(u:ℤ)*d - 16*(u:ℤ)*((u:ℤ)-1)
def edgeCap (d t u : ℕ) : ℤ := min (min (star d : ℤ) (R d t)) (groupEdge d u)
def rebate (x t : ℕ) : ℤ := if t > 12 then max 0 (price x t) else 0
def correction (x t : ℕ) (v : ℤ) : ℤ :=
  if x = 10 then
    if t = 14 then 28*42571 else
    if t = 12 ∨ t = 13 then min (18*42571) (46821*max 0 (v - if t = 12 then 140 else 156))
    else 0
  else 0

def noSmallTest (x t u : ℕ) : Bool :=
  if t = x+5 ∧ t < 17 ∨ t > 12 ∧ t+3*u > x+5 then true else
    let v := edgeCap (x+5) t u
    decide (183736 * (u:ℤ) ≤ fixCredit x + H x v + rebate x t + correction x t v)

set_option maxHeartbeats 5000000 in
theorem noSmallGrid : scan (fun i =>
    let x := i+10
    scan (fun j => scan (fun u => noSmallTest x (j+12) u) ((x+5)/5))
      (min 17 (x+5) - 12)) 51 = true := by decide +kernel

theorem noSmallArithmetic (x t u : ℕ) (low : 10 ≤ x) (high : x ≤ 61)
    (mt : 12 ≤ t) (top : t ≤ 17) (fit : t ≤ x + 5) (notall : t = x + 5 → 17 ≤ t)
    (groups : 5*u ≤ x + 5) (triple : t > 12 → t+3*u ≤ x+5) :
    183736*(u:ℤ) ≤ fixCredit x + H x (edgeCap (x+5) t u) + rebate x t +
      correction x t (edgeCap (x+5) t u) := by
  have h := lookup noSmallGrid (m:=x-10) (by omega)
  rw [show x-10+10 = x by omega] at h
  have l := lookup h (m:=t-12) (by omega)
  rw [show t-12+12 = t by omega] at l
  have r := lookup l (m:=u) (by omega)
  rw [noSmallTest,ite_eq_right (by omega)] at r
  exact of_decide_eq_true r

def Dsmall (l e s : ℤ) :=
  min ((if 6 ≤ e then 14 else 20)*545768) (2*l*(181923 + max 0 (181923-s*e)))
def Zfee (x l : ℤ) :=
  let e := x+5-l
  if x = 11 ∧ l ≤ 4 then min (Dsmall l e 42571)
    (max (234600*l) (2*l*181923 - min (2*(x+2)*42571) (e*42571-181923)))
  else Dsmall l e 42571

def smallAdj (x l t : ℤ) :=
  if 12 < t then price x t + (if x+5-l < t+3 then Tfee x else 0) else (0:ℤ)
def smallTest (x l t : ℕ) : Bool :=
  let e := x+5-l
  let v := (R e t : ℤ) + l
  if 32 ≤ x then decide (Tfee x + Dsmall l e 0 ≤ fixCredit x + H x v) else
  decide (Tfee x ≤ fixCredit x + max (H x v - Zfee x l + smallAdj x l t)
    (bare x + (l:ℤ)*(44696*((x:ℤ)+2)-272884)))

set_option maxHeartbeats 7500000 in
theorem smallGrid1 : scan (fun i =>
    let x := i+11
    scan (fun l => scan (fun t => smallTest x (l+2) (t+12)) (min 15 (x+5-(l+2))-12))
      (x+3)) 20 = true := by decide +kernel

set_option maxHeartbeats 7500000 in
theorem smallGrid2 : scan (fun i =>
    let x := i+32
    scan (fun l => smallTest x (l+2) 15) (x+3)) 29 = true := by decide +kernel

theorem smallArithmetic1 (x l t : ℕ) (lo : 11 ≤ x) (hi : x ≤ 31)
    (loL : 2 ≤ l) (hiL : l ≤ x+5) (m : 12 ≤ t) (top : t ≤ 15)
    (size : 12 < t → t+l ≤ x+5) :
    Tfee x ≤ fixCredit x + max (H x ((R (x+5-l) t : ℤ) + l) - Zfee x l + smallAdj x l t)
      (bare x + (l:ℤ)*(44696*((x:ℤ)+2)-272884)) := by
  have a := lookup smallGrid1 (m:=x-11) (by omega)
  rw [show x-11+11=x by omega] at a
  have b := lookup a (m:=l-2) (by omega)
  rw [show l-2+2=l by omega] at b
  have c := lookup b (m:=t-12) (by omega)
  rw [show t-12+12=t by omega,smallTest] at c
  rw [ite_eq_right (by omega)] at c
  exact of_decide_eq_true c

theorem smallArithmetic2 (x l : ℕ) (lo : 32 ≤ x) (hi : x ≤ 61)
    (loL : 2 ≤ l) (hiL : l ≤ x+5) :
    Tfee x + Dsmall l (↑(x+5-l)) 0 ≤ fixCredit x + H x ((R (x+5-l) 15 : ℤ) + l) := by
  have a := lookup smallGrid2 (m:=x-32) (by omega)
  rw [show x-32+32=x by omega] at a
  have b := lookup a (m:=l-2) (by omega)
  rw [show l-2+2=l by omega,smallTest] at b
  rw [ite_eq_left lo] at b
  exact of_decide_eq_true b

def n4 (x : ℤ) := 6*x
def n6 (x : ℤ) := 8*(x-2)
def largeRate (x i : ℤ) :=
  42571 - max ((6*918680+n4 x-1)/n4 x)
    (if i = 6 then (6*1407600+n6 x-1)/n6 x else 0)
def largeQ (x i : ℤ) :=
  let q := 10000*44696*4*(x-4)/918680
  if i = 6 then min q (10000*44696*6*(x-6)/1407600) else q
def incident (x i : ℤ) := if i = 6 then n6 x else n4 x
def vLarge (x i : ℕ) : ℤ :=
  let e := x+5-i-1
  (star e : ℤ)+2*e+(if i = 6 then 4 else 0)

def vNet (x i l : ℕ) :=
  let e := x+5-l
  let v := vLarge x i
  if l = 0 then H x v else
    H x (min v ((R e 15:ℤ)+l)) - Dsmall l e (max 0 (largeRate x i))

def largeCond (x i l : ℕ) : Bool :=
  let s := largeRate x i
  let q := largeQ x i
  let V := vNet x i l
  let W := fixCredit x - Tfee x
  if 0 ≤ s then decide (0 ≤ W+V) else
    decide (10000 < q ∧ 0 ≤ q*W + 10000*(bare x+16*44696*x) +
      (q-10000)*(V+42571*incident x i))

set_option maxHeartbeats 6500000 in
theorem largeGrid : scan (fun h =>
    let x := h+17
    scan (fun j => scan (fun l => decide (l = 1) || largeCond x (4+2*j) l)
      (x+5)) 1) 14 = true := by decide +kernel

theorem largeArithmetic (x i l : ℕ) (lo : 17 ≤ x) (hi : x ≤ 31)
    (kind : i = 4 ∨ i = 6) (bound : l ≤ x+5) (ne : l ≠ 1) :
    largeCond x i l = true := by
  have a := lookup largeGrid (m:=x-17) (by omega)
  rw [show x-17+17=x by omega] at a
  have b := lookup a (m:=(i-4)/2) (by omega)
  rw [show 4+2*((i-4)/2)=i by omega] at b
  have c := lookup b bound
  simpa [ne] using c

theorem physical_cap (L : Link S B U) : degree B U ≤ 4845 := by
  have sub : res B U ⊆ (S \ U).powersetCard 4 :=
    fun X h => mem_powersetCard.mpr (res_fit L X h)
  obtain ⟨s,c⟩ := mem_powersetCard.mp L.face
  have h := card_le_card sub
  rw [card_powersetCard,card_sdiff_of_subset s,L.ground,c,show Nat.choose (25-5) 4 = 4845 by decide] at h
  rw [← res_card]
  omega

theorem near_count (L : Link S B U) : ((near S B U).card : ℤ) ≤ 1491 := by
  have low : (∑ _D ∈ near S B U, (13 : ℤ)) ≤ ∑ D ∈ near S B U, degree B D :=
    sum_le_sum fun _ h => (mem_filter.mp h).2
  rw [sum_const,nsmul_eq_mul] at low
  have c := near_sum L
  have d := physical_cap L
  omega

theorem tail_rounded (L : Link S B U) (big : 180 ≤ g B U)
    (u : ℤ) (groups : 5*u ≤ degree B U) :
    183736*u + penalty B U + 136000*132 ≤ balance S B U := by
  have cr : (∑ D ∈ near S B U, 17 * tailCredit (g B U) (degree B D)) ≤
      ∑ D ∈ near S B U, (12500 * price (g B U) (degree B D) + 12499) := by
    apply sum_le_sum
    intro D _
    have e : rate (g B U) = 260 := by unfold rate; omega
    have eq : Ccredit (g B U) (degree B D) = tailCredit (g B U) (degree B D) := by
      rw [Ccredit,e]; rfl
    rw [price,eq]
    omega
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at cr
  have a : 17000 * (g B U * (32719 * g B U - 1903200)) ≤ 12500 * old (g B U) + 12499 := by
    have es : slope (g B U) = 327190 := by unfold slope; omega
    have ei : intercept (g B U) = -19031881 := by unfold intercept; omega
    rw [old,es,ei,mul_sub (g B U),mul_add (g B U),
      mul_left_comm (g B U) 32719,mul_left_comm (g B U) 327190,
      mul_comm (g B U) 1903200, mul_comm (g B U) (-19031881)]
    omega
  have h := tail_balance L big u groups
  have nlim := near_count L
  unfold balance penalty
  omega

theorem effective_basic (L : Link S B U) : scaledCost S B U + fixCredit (g B U) ≤ balance S B U :=
  le_trans (le_add_of_nonneg_right (sum_nonneg fun D _ =>
    le_max_left 0 (price (g B U) (degree B D)))) (effective L)

theorem credit_early (L : Link S B U) (hi : g B U ≤ 30) :
    scaledCost S B U ≤ balance S B U := by
  have chk : scan (fun i => decide (0 ≤ fixCredit i)) 30 = true := by decide +kernel
  have h := g_nonneg L
  have a := lookup chk (m:=(g B U).toNat) (by omega)
  rw [Int.toNat_of_nonneg h] at a
  have c := of_decide_eq_true a
  have z := effective_basic L
  omega

theorem H_bound (L : Link S B U) (v : ℤ) (hv : n B U 3 ≤ v) :
    H (g B U) v + penalty B U ≤ scaledCost S B U := by
  have d : degree B U = g B U + 5 := by unfold g; omega
  rw [cost_eq L,P,d,show g B U+5-1=g B U+4 by omega]
  unfold H PM penalty
  omega

theorem effective_plus (L : Link S B U) {D : Finset α} (hd : D ∈ near S B U) :
    scaledCost S B U + fixCredit (g B U) + max 0 (price (g B U) (degree B D)) ≤
      balance S B U := by
  have m : max 0 (price (g B U) (degree B D)) ≤
      ∑ V ∈ near S B U, max 0 (price (g B U) (degree B V)) :=
    single_le_sum (fun V _ => le_max_left 0 (price (g B U) (degree B V))) hd
  have e := effective L
  omega

structure Labels (S : Finset α) (B M : Finset (Finset α)) (U : Finset α)
    (u : ℤ) (f : Finset α → ℤ) : Prop extends Marked S B M U u where
  cap : ∀ T ∈ M, f T ≤ fee (w B T)
  fixed : g B U = 3 → (∃ V ∈ extLevel S U 6, w B V = 7) →
    ∀ T ∈ M, w B T = 1 → f T ≤ 117300
  cheap : ∀ T ∈ M, w B T = 6 → (∃ D ∈ extLevel S T 7, 3 ≤ degree B D) → f T ≤ 545768
  twin : ∀ T ∈ M, w B T = 2 → ∃ V ∈ M, V ≠ T ∧ src B T = src B V ∧
    ∀ X ∈ src B T, ∀ Y ∈ src B T, X ≠ Y → X ∩ Y = T ∪ V

theorem extension_one (L : Link S B U) {T : Finset α} (h : T ∈ extLevel S U 6) :
    ∃ x ∈ S \ U, T = insert x U := by
  obtain ⟨t,u⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_powersetCard.mp t
  have c := (mem_powersetCard.mp L.face).2
  have one : (T \ U).card = 1 := by rw [card_sdiff_of_subset u,b,c]
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  have e : x ∈ T \ U := by rw [hx]; exact mem_singleton_self _
  obtain ⟨xt,xu⟩ := mem_sdiff.mp e
  refine ⟨x,mem_sdiff.mpr ⟨a xt,xu⟩,?_⟩
  rw [← sdiff_union_of_subset u,hx,singleton_union]

theorem point_proj {x : α} (B : Finset (Finset α)) (h : x ∈ S \ U) :
    (res B U).filter (x ∈ ·) = (src B (insert x U)).image (· \ U) ∧
    (((res B U).filter (x ∈ ·)).card : ℤ) = degree B (insert x U) := by
  have s : ({x} : Finset α) ⊆ S \ U := singleton_subset_iff.mpr h
  have a := res_through B s
  have b := res_degree B s
  simpa only [singleton_subset_iff, union_singleton] using And.intro a b

theorem res_partners {M : Finset (Finset α)} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) :
    ∀ x ∈ support S B M U, ∃ y ∈ support S B M U, y ≠ x ∧
      (res B U).filter (x ∈ ·) = (res B U).filter (y ∈ ·) ∧
      (((res B U).filter (x ∈ ·)).card = 2 ∨ (((res B U).filter (x ∈ ·)).card = 3 ∧
        ∀ X ∈ (res B U).filter (x ∈ ·), ∀ Y ∈ (res B U).filter (x ∈ ·),
          X ≠ Y → X ∩ Y = {x,y})) := by
  intro x hx
  obtain ⟨xs,s⟩ := mem_filter.mp hx
  obtain ⟨mt,wt⟩ := mem_filter.mp s
  obtain ⟨xp,xd⟩ := point_proj B xs
  rcases wt with h|h
  · obtain ⟨V,vm,ne,e⟩ := m.paired _ s
    obtain ⟨y,ys,rfl⟩ := extension_one L (m.sub (mem_filter.mp vm).1)
    refine ⟨y,mem_filter.mpr ⟨ys,vm⟩,fun z => ne (by rw [z]),?_,Or.inl ?_⟩
    · rw [xp,(point_proj B ys).1]
      unfold src
      rw [e]
    · unfold w at h
      omega
  · obtain ⟨V,vm,ne,e,dis⟩ := m.twin _ mt h
    obtain ⟨y,ys,rfl⟩ := extension_one L (m.sub vm)
    have vy : w B (insert y U) = 2 := by
      unfold w at *
      rw [degree_card] at h ⊢
      unfold src at e
      rw [← e]
      exact h
    refine ⟨y,mem_filter.mpr ⟨ys,mem_filter.mpr ⟨vm,Or.inr vy⟩⟩,fun z => ne (by rw [z]),
      by rw [xp,(point_proj B ys).1,e],Or.inr ⟨by unfold w at h; omega,?_⟩⟩
    intro X hX Y hY diff
    rw [xp] at hX hY
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hX
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hY
    have pq := dis P hP Q hQ (fun eq => diff (by rw [eq]))
    have xx := (mem_sdiff.mp xs).2
    have yy := (mem_sdiff.mp ys).2
    have cut : (P \ U) ∩ (Q \ U) = (P ∩ Q) \ U := by ext t; simp; tauto
    rw [cut,pq]
    ext t
    simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    by_cases a : t = x
    · subst t; simp [xx]
    by_cases b : t = y
    · subst t; simp [yy]
    simp [a,b]

theorem no_two_three {M : Finset (Finset α)} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (hg : g B U = 3)
    {V : Finset α} (v : V ∈ extLevel S U 6) (hi : 6 ≤ w B V)
    {T : Finset α} (t : T ∈ M) : w B T ≠ 2 := by
  intro wt
  obtain ⟨W,b,ne,eq,dis⟩ := m.twin T t wt
  have vx : V ≠ T := by intro h; rw [h] at hi; omega
  have hiD := coextension L (m.sub t) (mem_erase.mpr ⟨vx,v⟩)
  have count : 1 < (src B (T ∪ V)).card := by
    have h := hiD.2
    unfold g at hg
    rw [degree_card B (T ∪ V)] at h
    unfold src
    omega
  obtain ⟨X,x,Y,y,xy⟩ := one_lt_card.mp count
  obtain ⟨xb,sx⟩ := mem_filter.mp x
  obtain ⟨yb,sy⟩ := mem_filter.mp y
  have p := dis X (mem_filter.mpr ⟨xb,Finset.Subset.trans subset_union_left sx⟩)
    Y (mem_filter.mpr ⟨yb,Finset.Subset.trans subset_union_left sy⟩) xy
  have s : T ∪ V ⊆ T ∪ W := by
    rw [← p]
    exact fun _ z => mem_inter.mpr ⟨sx z,sy z⟩
  have hW := coextension L (m.sub t) (mem_erase.mpr ⟨ne,m.sub b⟩)
  have z : T ∪ V = T ∪ W := eq_of_subset_of_card_le s
    (by rw [(mem_powersetCard.mp (mem_filter.mp hW.1).1).2,
      (mem_powersetCard.mp (mem_filter.mp hiD.1).1).2])
  have same : V = W := anchor_inj L (m.sub t) (mem_erase.mpr ⟨vx,v⟩)
    (mem_erase.mpr ⟨ne,m.sub b⟩) z
  rw [same,w,degree_card] at hi
  rw [w,degree_card] at wt
  unfold src at eq
  rw [eq] at wt
  omega

theorem fixed_three {M : Finset (Finset α)} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (hg : g B U = 3)
    {V : Finset α} (v : V ∈ extLevel S U 6) (hi : w B V = 7) :
    183736*u + (∑ T ∈ M, f T) ≤ scaledCost S B U := by
  have one : ∀ T ∈ M, w B T = 1 := by
    intro T t
    have a := m.allowed T t
    have b := no_two_three L m hg v (by omega) t
    by_contra ne
    have z := m.large T t (by omega)
    have c := large_cap L (m.sub t) z (mem_erase.mpr ⟨by intro eq; rw [eq] at hi; omega,v⟩)
    omega
  have vm : V ∉ M := by intro t; have := one V t; omega
  let A := (extLevel S U 6).erase V
  have s : M ⊆ A := by
    intro T t
    exact mem_erase.mpr ⟨fun eq => vm (eq ▸ t),m.sub t⟩
  have ea := sum_erase_add _ (w B) v
  rw [sum_w L,hg,hi] at ea
  have c : units B M = (M.card:ℤ) := by
    rw [units,sum_congr (show M=M from rfl) one,sum_const,nsmul_eq_mul,mul_one]
  have remove := sum_sdiff s (f:=w B)
  have rem : units B (A \ M) = 5-(M.card:ℤ) := by
    unfold units at c ⊢
    unfold A at remove ⊢
    omega
  have z := units_bounds L _ (Finset.Subset.trans (sdiff_subset : A \ M ⊆ A) (erase_subset _ _))
  have bound : (∑ T ∈ A \ M, w B T * w B T) ≤
      (5-(M.card:ℤ))*(5-(M.card:ℤ)) := by
    rw [← rem,units,sum_mul]
    apply sum_le_sum
    intro T t
    have nn : ∀ D ∈ A \ M, 0 ≤ w B D :=
      fun D h => w_nonneg L (mem_filter.mp (mem_erase.mp (mem_sdiff.mp h).1).2).1
    exact mul_le_mul_of_nonneg_left (single_le_sum nn t) (nn T t)
  have a : (∑ T ∈ M, w B T*w B T) = (M.card:ℤ) := by
    rw [← c,units]
    exact sum_congr rfl fun T t => by rw [one T t,one_mul]
  have sq : localSquare S B U ≤ 49 + (M.card:ℤ) +
      (5-(M.card:ℤ))*(5-(M.card:ℤ)) := by
    have e : (∑ T ∈ A, w B T*w B T)+w B V*w B V = localSquare S B U :=
      sum_erase_add _ _ v
    rw [hi,← sum_sdiff s,a] at e
    omega
  have paid : (∑ T ∈ M, f T) ≤ (M.card:ℤ)*117300 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun T t => m.fixed hg ⟨V,v,hi⟩ T t (one T t)
  have b := overlap_bound L
  have p : P B U = 56 := by
    rw [P, show degree B U = 8 by unfold g at hg; omega]; decide
  rw [I,hg,p,show base 3 = 11465652 by decide] at b
  have lim := m.spent
  have cases : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 ∨ M.card = 3 ∨ M.card = 4 ∨ M.card = 5 := by omega
  rcases cases with k|k|k|k|k|k <;> rw [k] at sq paid <;> omega

/-- When there are two six-marks at g=6, each has a tripled residual. -/
theorem six_discount {M : Finset (Finset α)} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (hi : g B U ≤ 6) :
    (∑ T ∈ M, f T) ≤ bill B M - (if (sixes B M).card = 2 then 1723664 else 0) := by
  by_cases hs : (sixes B M).card = 2
  · have disc : ∀ T ∈ M, f T + (if w B T = 6 then 861832 else 0) ≤ fee (w B T) := by
      intro T t
      by_cases q : w B T = 6
      · have card : 0 < ((sixes B M).erase T).card := by
          rw [card_erase_of_mem (show T ∈ sixes B M from mem_filter.mpr ⟨t,q⟩),hs]
          decide
        obtain ⟨V,hv⟩ := card_pos.mp card
        obtain ⟨ne,v⟩ := mem_erase.mp hv
        obtain ⟨vm,dv⟩ := mem_filter.mp v
        obtain ⟨h,r⟩ := coextension L (m.sub t) (mem_erase.mpr ⟨ne,m.sub vm⟩)
        have z : 3 ≤ degree B (T ∪ V) := by unfold g at hi; omega
        have d := m.cheap T t q ⟨T ∪ V,h,z⟩
        rw [q,show fee 6 = 1407600 by decide,ite_eq_left rfl]
        omega
      · rw [ite_eq_right q,add_zero]
        exact m.cap T t
    have e := sum_le_sum disc
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at e
    change (∑ T ∈ M, f T) + ((sixes B M).card : ℤ)*861832 ≤ bill B M at e
    rw [ite_eq_left hs]
    omega
  · rw [ite_eq_right hs,sub_zero]
    exact sum_le_sum m.cap

theorem ordinary_low {M : Finset (Finset α)} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (lo : 1 ≤ g B U) (hi : g B U ≤ 6)
    (o1 : g B U = 1 → ∀ T ∈ extLevel S U 6, w B T ≠ 4)
    (o2 : g B U = 2 → ∀ T ∈ extLevel S U 6, w B T ≠ 6)
    (o3 : g B U = 3 → (sixes B M).card = 0) :
    183736*u + (∑ T ∈ M, f T) ≤ balance S B U := by
  apply le_trans _ (credit_early L (by omega))
  by_cases fixed : g B U = 3 ∧ ∃ V ∈ extLevel S U 6, w B V = 7
  · obtain ⟨hg,V,hv,h⟩ := fixed
    exact fixed_three L m hg hv h
  have ordinary : ∀ V ∈ extLevel S U 6,
      (g B U = 1 → w B V ≤ 3) ∧ (g B U = 2 → w B V ≤ 5) ∧ (g B U = 3 → w B V ≤ 6) := by
    intro V hv
    have d : w B V ≤ g B U+4 := by
      have a := w_le B (mem_filter.mp hv).2
      unfold g; omega
    have c := sum_cap L hv
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · have := o1 h V hv; omega
    · have := o2 h V hv; omega
    · have e : w B V ≠ 7 := fun z => fixed ⟨h,V,hv,z⟩
      omega
  have z := marked_low L m.toMarked lo hi ordinary o3
  have d := six_discount L m hi
  omega

theorem ordinary_fill {M : Finset (Finset α)} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (lo : 7 ≤ g B U) (hi : g B U ≤ 16)
    (others : (∀ T ∈ M, w B T = 1 ∨ w B T = 2) → g B U ≤ 10 ∧
      (g B U = 10 → M.Nonempty)) :
    183736*u + (∑ T ∈ M, f T) + 198560 ≤ balance S B U := by
  have cap : (∑ T ∈ M, f T) ≤ bill B M := sum_le_sum m.cap
  apply le_trans _ (credit_early L (by omega))
  by_cases sm : ∀ T ∈ M, w B T = 1 ∨ w B T = 2
  · have eq : smallSet B M = M := filter_true_of_mem sm
    have ne := no_lone L M m.sub m.paired
    rw [eq] at ne
    have skip : g B U ≠ 10 ∨ units B M ≠ 0 := by
      by_cases h : g B U = 10
      · obtain ⟨V,v⟩ := (others sm).2 h
        have b : w B V ≤ units B M := single_le_sum
          (fun T t => w_nonneg L (mem_filter.mp (m.sub t)).1) v
        have p := sm V v
        exact Or.inr (by omega)
      exact Or.inl h
    have b := fill_range L M m.sub sm lo (others sm).1 ne skip u m.groups
    omega
  · have has : ∃ T ∈ M, largeMark S B T := by
      by_contra n
      apply sm
      intro T t
      have a := m.allowed T t
      have b : ¬ (w B T = 4 ∨ w B T = 6) := fun e => n ⟨T,t,m.large T t e⟩
      omega
    have b := large_range_actual L M m.sub (fun T t q => m.large T t (Or.inr q)) has lo hi u m.groups
    omega

theorem augmented_refund (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6)
    (paired : partners B M) {D : Finset α}
    (us : U ⊆ D) (cd : D.card = 8) (bonus : ℤ)
    (room : 68000*(((smallSet B M).filter (· ⊆ D)).card : ℤ)+bonus ≤ 267750) :
    countBy B M refund + bonus*(degree B D*(degree B D - 1)) ≤ 136000*n B U 2 + 267750*n B U 3 := by
  have eq : countBy B M refund = 68000 * ∑ T ∈ smallSet B M, degree B T * (degree B T - 1) := by
    rw [countBy,mul_sum,smallSet,sum_filter]
    apply sum_congr rfl
    intro T _
    simp [refund,w]
    rfl
  rw [eq]
  simp only [pair_repl]
  rw [sum_comm]
  unfold n localPairs
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro X hx
  rw [sum_comm,← sum_add_distrib]
  apply sum_le_sum
  intro Y hy
  by_cases xy : X = Y
  · subst Y
    simp [(mem_powersetCard.mp (L.fit hx)).2]
  simp only [xy,ne_eq,not_false_eq_true,true_and]
  rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  by_cases ds : D ⊆ X ∩ Y
  · have top : (X ∩ Y).card < 9 := by
      by_contra! h
      have cx := (mem_powersetCard.mp (L.fit hx)).2
      have cy := (mem_powersetCard.mp (L.fit hy)).2
      have ex : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
      have ey : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact xy (ex.symm.trans ey)
    have eqD := eq_of_subset_of_card_le ds (by omega)
    rw [ite_eq_left ds,mul_one,← eqD,ite_eq_right
      (show ¬ (U ⊆ D ∧ D.card = 5+2) by omega),ite_eq_left
      (show U ⊆ D ∧ D.card = 5+3 from ⟨us,cd⟩)]
    omega
  rw [ite_eq_right ds,mul_zero,add_zero]
  let F := (smallSet B M).filter (· ⊆ X ∩ Y)
  by_cases hf : F.Nonempty
  · obtain ⟨T,ht⟩ := hf
    obtain ⟨tm,ti⟩ := mem_filter.mp ht
    obtain ⟨V,vm,ne,same⟩ := paired T tm
    have vx : V ⊆ X := by
      have h : X ∈ B.filter (T ⊆ ·) := mem_filter.mpr ⟨hx, Finset.Subset.trans ti inter_subset_left⟩
      rw [same] at h
      exact (mem_filter.mp h).2
    have vy : V ⊆ Y := by
      have h : Y ∈ B.filter (T ⊆ ·) := mem_filter.mpr ⟨hy, Finset.Subset.trans ti inter_subset_right⟩
      rw [same] at h
      exact (mem_filter.mp h).2
    have low : ({V,T} : Finset (Finset α)) ⊆ F := by
      intro D hd
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl
      · exact mem_filter.mpr ⟨vm,fun _ h => mem_inter.mpr ⟨vx h,vy h⟩⟩
      · exact ht
    have count := card_le_card low
    rw [card_insert_of_notMem (by simpa using ne),card_singleton] at count
    have subF : F ⊆ extLevel (X ∩ Y) U 6 := by
      intro D hd
      obtain ⟨dm,di⟩ := mem_filter.mp hd
      obtain ⟨ds,du⟩ := mem_filter.mp (sub (mem_filter.mp dm).1)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨di,(mem_powersetCard.mp ds).2⟩,du⟩
    have high := card_le_card subF
    have ui := Finset.Subset.trans (mem_filter.mp (sub (mem_filter.mp tm).1)).2 ti
    have cu := (mem_powersetCard.mp L.face).2
    rw [extLevel,card_filter_powersetCard_subset U (X ∩ Y) 6 ui (by omega),cu,
      show 6-5 = 1 by decide,Nat.choose_one_right] at high
    have top : (X ∩ Y).card < 9 := by
      by_contra! h
      have cx := (mem_powersetCard.mp (L.fit hx)).2
      have cy := (mem_powersetCard.mp (L.fit hy)).2
      have ex : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
      have ey : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact xy (ex.symm.trans ey)
    unfold F at high count
    rcases (show (X ∩ Y).card = 7 ∨ (X ∩ Y).card = 8 by omega) with k|k
    · rw [ite_eq_left (show U ⊆ X ∩ Y ∧ (X ∩ Y).card = 5 + 2 from ⟨ui,k⟩),
        ite_eq_right (show ¬ (U ⊆ X ∩ Y ∧ (X ∩ Y).card = 5+3) by omega)]
      omega
    · rw [ite_eq_right (show ¬ (U ⊆ X ∩ Y ∧ (X ∩ Y).card = 5+2) by omega),
        ite_eq_left (show U ⊆ X ∩ Y ∧ (X ∩ Y).card = 5 + 3 from ⟨ui,k⟩)]
      omega
  · have e := not_nonempty_iff_eq_empty.mp hf
    unfold F at e
    rw [e,card_empty,Nat.cast_zero,mul_zero]
    split <;> split <;> decide


theorem choose_pair_extensions (L : Link S B U) {T D : Finset α}
    (ht : T ∈ extLevel S U 6) (hd : D ∈ extLevel S T 8) :
    ∃ V ∈ extLevel S U 6, ∃ W ∈ extLevel S U 6, V ≠ T ∧ W ≠ T ∧ V ≠ W ∧
      extLevel D U 6 = {T,V,W} ∧ V ⊆ D ∧ W ⊆ D := by
  obtain ⟨d,td⟩ := mem_filter.mp hd
  obtain ⟨ds,cd⟩ := mem_powersetCard.mp d
  obtain ⟨t,ut⟩ := mem_filter.mp ht
  obtain ⟨_,ct⟩ := mem_powersetCard.mp t
  have cu := (mem_powersetCard.mp L.face).2
  have ud := Finset.Subset.trans ut td
  have count : (extLevel D U 6).card = 3 := by
    rw [extLevel,card_filter_powersetCard_subset U D 6 ud (by omega),cu,cd]
    decide
  have mt : T ∈ extLevel D U 6 := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨td,ct⟩,ut⟩
  have two : 1 < ((extLevel D U 6).erase T).card := by rw [card_erase_of_mem mt,count]; decide
  obtain ⟨V,hv,W,hw,diff⟩ := one_lt_card.mp two
  obtain ⟨vt,v⟩ := mem_erase.mp hv
  obtain ⟨wt,w⟩ := mem_erase.mp hw
  have sub : extLevel D U 6 ⊆ extLevel S U 6 := by
    intro Z hz
    obtain ⟨s,u⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_powersetCard.mp s
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Finset.Subset.trans a ds,b⟩,u⟩
  refine ⟨V,sub v,W,sub w,vt,wt,diff,?_,(mem_powersetCard.mp (mem_filter.mp v).1).1,
    (mem_powersetCard.mp (mem_filter.mp w).1).1⟩
  symm
  apply eq_of_subset_of_card_le
  · intro Z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [Ne.symm vt,Ne.symm wt]),
      card_insert_of_notMem (by simpa using diff),card_singleton,count]

theorem outside_shape (L : Link S B U) {T V W D : Finset α}
    (ht : T ∈ extLevel S U 6) (hg : g B U = 3)
    (mark : largeMark S B T) (six : w B T = 6)
    (v : V ∈ extLevel S U 6) (w' : W ∈ extLevel S U 6)
    (vt : V ≠ T) (wt : W ≠ T) (diff : V ≠ W)
    (td : T ⊆ D) (vd : V ⊆ D) (wd : W ⊆ D) (high : 2 ≤ degree B D) :
    degree B (T ∪ V) = 2 ∧ degree B (T ∪ W) = 2 ∧
      1 ≤ w B V ∧ w B V ≤ 2 ∧ 1 ≤ w B W ∧ w B W ≤ 2 ∧
      (∀ Z ∈ extLevel S U 6, Z ≠ T → Z ≠ V → Z ≠ W → w B Z ≤ 1) := by
  obtain ⟨dv,av⟩ := coextension L ht (mem_erase.mpr ⟨vt,v⟩)
  obtain ⟨dw,aw⟩ := coextension L ht (mem_erase.mpr ⟨wt,w'⟩)
  have ne : T ∪ V ≠ T ∪ W := fun e => diff
    (anchor_inj L ht (mem_erase.mpr ⟨vt,v⟩) (mem_erase.mpr ⟨wt,w'⟩) e)
  have h := mark_budget L ht mark
  let r := fun Z => max 0 (degree B Z - 1)
  let A := ((extLevel S T 7).erase (T ∪ W)).erase (T ∪ V)
  have e : (∑ Z ∈ A, r Z) + r (T ∪ V) + r (T ∪ W) ≤ 2 := by
    rw [show (∑ Z ∈ A, r Z) + r (T ∪ V) = _ from sum_erase_add _ r
      (mem_erase.mpr ⟨ne,dv⟩),sum_erase_add _ r dw]
    rw [six] at h
    exact h
  have dn : 0 ≤ ∑ Z ∈ A, r Z := sum_nonneg fun _ _ => le_max_left _ _
  have lv := degree_anti B (union_subset td vd)
  have lw := degree_anti B (union_subset td wd)
  have v1 := degree_anti B vd
  have w1 := degree_anti B wd
  unfold r at e dn
  unfold g at hg
  refine ⟨by omega,by omega,by unfold w; omega,by omega,by unfold w; omega,by omega,?_⟩
  intro Z z zt zv zw
  have m : Z ∈ (extLevel S U 6).erase T := mem_erase.mpr ⟨zt,z⟩
  obtain ⟨a,b⟩ := coextension L ht m
  have aa : T ∪ Z ∈ A := mem_erase.mpr
    ⟨fun eq => zv (anchor_inj L ht m (mem_erase.mpr ⟨vt,v⟩) eq),mem_erase.mpr
      ⟨fun eq => zw (anchor_inj L ht m (mem_erase.mpr ⟨wt,w'⟩) eq),a⟩⟩
  have t : r (T ∪ Z) ≤ ∑ Z ∈ A, r Z :=
    single_le_sum (fun Y _ => le_max_left 0 (degree B Y - 1)) aa
  unfold r at t
  omega

theorem marked3_basic {M : Finset (Finset α)} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (hg : g B U = 3)
    {T : Finset α} (tm : T ∈ M) (six : w B T = 6) :
    (∀ V ∈ M.erase T, w B V = 1) ∧
    (183736*u + (∑ V ∈ M, f V) ≤ f T + 234600*((M.erase T).card:ℤ)) ∧
    countBy B M refund = 136000*((M.erase T).card:ℤ) ∧
    smallSet B M = M.erase T := by
  have ht := m.sub tm
  have hm := m.large T tm (Or.inr six)
  have one : ∀ V ∈ M.erase T, w B V = 1 := by
    intro V v
    obtain ⟨ne,vm⟩ := mem_erase.mp v
    have cap := large_cap L ht hm (mem_erase.mpr ⟨ne,m.sub vm⟩)
    have allowed := m.allowed V vm
    have n := no_two_three L m hg ht six.ge vm
    omega
  refine ⟨one,?_,?_,?_⟩
  · have e : (∑ V ∈ M.erase T, f V) ≤ ∑ _V ∈ M.erase T, (234600:ℤ) := by
      apply sum_le_sum
      intro V v
      have b := m.cap V (mem_erase.mp v).2
      rw [one V v,show fee 1 = 234600 by decide] at b
      exact b
    rw [sum_const,nsmul_eq_mul] at e
    have cost := m.spent
    have h := sum_erase_add _ f tm
    rw [mul_comm 234600]
    omega
  · rw [countBy,← sum_erase_add _ _ tm,six,show refund 6 = 0 by decide,add_zero]
    rw [sum_congr (show M.erase T = M.erase T from rfl)
      (show ∀ V ∈ M.erase T, refund (w B V) = (136000:ℤ) from
        fun V v => by rw [one V v]; decide),sum_const,nsmul_eq_mul,mul_comm 136000]
  · ext V
    constructor
    · intro v
      obtain ⟨vm,vh⟩ := mem_filter.mp v
      exact mem_erase.mpr ⟨by intro eq; subst V; omega,vm⟩
    · intro v
      exact mem_filter.mpr ⟨(mem_erase.mp v).2,Or.inl (one V v)⟩

theorem cheap_three {M : Finset (Finset α)} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (hg : g B U = 3)
    {T : Finset α} (tm : T ∈ M) (six : w B T = 6) (cheap : f T ≤ 545768) :
    183736*u + (∑ V ∈ M, f V) ≤ scaledCost S B U := by
  obtain ⟨one,bill,eq,_⟩ := marked3_basic L m hg tm six
  let A := M.erase T
  let E := (extLevel S U 6).erase T
  have sub : A ⊆ E := fun _ v => mem_erase.mpr ⟨(mem_erase.mp v).1,m.sub (mem_erase.mp v).2⟩
  have ua : units B A = (A.card:ℤ) := by
    rw [units,sum_congr (show A=A from rfl) one,sum_const,nsmul_eq_mul,mul_one]
  have ue : units B E = 6 := by
    have e := sum_erase_add _ (w B) (m.sub tm)
    rw [sum_w L,hg,six] at e
    unfold units E; omega
  have rem : units B (E \ A) = 6 - (A.card:ℤ) := by
    have h := sum_sdiff sub (f:=w B)
    unfold units at ua ue ⊢
    omega
  have sub' : E \ A ⊆ extLevel S U 6 := Finset.Subset.trans sdiff_subset (erase_subset _ _)
  have b := fill_square L _ sub' 3 (by decide) (by
    intro V v
    rw [← hg]
    exact large_cap L (m.sub tm) (m.large _ tm (Or.inr six)) (mem_sdiff.mp v).1)
  rw [rem] at b
  have q := (units_bounds L _ sub').1
  rw [rem] at q
  have sa : (∑ V ∈ A, w B V * w B V) = (A.card:ℤ) := by
    rw [← ua,units]
    exact sum_congr rfl fun V v => by rw [one V v,one_mul]
  have sq : (∑ V ∈ E \ A, w B V*w B V) + (A.card:ℤ) + 36 = localSquare S B U := by
    rw [← sa,sum_sdiff sub]
    have z := sum_erase_add _ (fun V => w B V*w B V) (m.sub tm)
    rw [six] at z
    exact z
  have o := overlap_bound L
  have p : P B U = 56 := by rw [P,show degree B U = 8 by unfold g at hg; omega]; decide
  rw [I,hg,p,show base 3 = 11465652 by decide] at o
  have r := small_refund L M m.sub m.paired
  rw [eq] at r
  have d : scaledCost S B U = 9322800 - 178571*localSquare S B U +
      136000*n B U 2 + 267750*n B U 3 := by rw [scaledCost,hg]; rfl
  change 136000*(A.card:ℤ) ≤ _ at r
  change _ ≤ f T + 234600*(A.card:ℤ) at bill
  have cases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨
      A.card = 4 ∨ A.card = 5 ∨ A.card = 6 := by omega
  rcases cases with k|k|k|k|k|k|k <;> rw [k] at b bill sq r <;>
    simp [fillSquare,slack] at b <;> omega

theorem pair_three_high (L : Link S B U) {T V W D : Finset α}
    (ht : T ∈ extLevel S U 6) (hg : g B U = 3) (six : w B T = 6)
    (v : V ∈ extLevel S U 6) (w' : W ∈ extLevel S U 6)
    (diff : V ≠ W)
    (td : T ⊆ D) (vd : V ⊆ D) (wd : W ⊆ D) (high : 2 ≤ degree B D)
    (dv : degree B (T ∪ V) = 2) (dw : degree B (T ∪ W) = 2)
    (hv : w B V = 2) (hw : w B W = 2) :
    6 ≤ n B U 2 + 2*n B U 3 := by
  have key : ∀ Z ∈ extLevel S U 6, Z ⊆ D → degree B (T ∪ Z) = 2 → w B Z = 2 →
      src B Z = src B D ∪ (src B U \ src B T) := by
    intro Z z zd tz wz
    have sub : src B D ⊆ src B (T ∪ Z) := by
      intro X h
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,
        Finset.Subset.trans (union_subset td zd) (mem_filter.mp h).2⟩
    have eq : src B D = src B (T ∪ Z) := by
      apply eq_of_subset_of_card_le sub
      rw [degree_card] at tz high
      unfold src
      omega
    have inc : src B Z ⊆ src B D ∪ (src B U \ src B T) := by
      intro X hx
      obtain ⟨b,x⟩ := mem_filter.mp hx
      by_cases y : T ⊆ X
      · rw [eq]
        exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨b,union_subset y x⟩))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨b,Finset.Subset.trans (mem_filter.mp z).2 x⟩,fun h => y (mem_filter.mp h).2⟩))
    apply eq_of_subset_of_card_le inc
    have s : src B T ⊆ src B U := by
      intro X x
      exact mem_filter.mpr ⟨(mem_filter.mp x).1,
        Finset.Subset.trans (mem_filter.mp ht).2 (mem_filter.mp x).2⟩
    refine le_trans (card_union_le _ _) ?_
    rw [eq,card_sdiff_of_subset s]
    rw [w,degree_card] at wz
    unfold w at six
    unfold g at hg
    rw [degree_card] at six hg tz
    unfold src
    omega
  have eq := (key V v vd dv hv).trans (key W w' wd dw hw).symm
  have deg : degree B (V ∪ W) = 3 := by
    have same : src B (V ∪ W) = src B V := by
      ext X
      constructor
      · intro h
        exact mem_filter.mpr ⟨(mem_filter.mp h).1,Finset.Subset.trans subset_union_left (mem_filter.mp h).2⟩
      · intro h
        have h' : X ∈ src B W := eq ▸ h
        exact mem_filter.mpr ⟨(mem_filter.mp h).1,union_subset (mem_filter.mp h).2 (mem_filter.mp h').2⟩
    unfold src at same
    rw [degree_card,same,← degree_card]
    unfold w at hv; omega
  have mem := (coextension L v (mem_erase.mpr ⟨Ne.symm diff,w'⟩)).1
  have pos : ∀ D ∈ extLevel S V 7, 0 ≤ degree B D * (degree B D - 1) := by
    intro E _
    simpa only [zero_mul] using falling_mono (show (0:ℤ) ≤ 0 by decide) (degree_nonneg B E)
  have b := le_trans (single_le_sum pos mem) (anchor_bound L v)
  rw [deg] at b
  exact b

theorem shape_square (L : Link S B U) {T V W : Finset α} (hg : g B U = 3)
    (ht : T ∈ extLevel S U 6) (six : w B T = 6)
    (v : V ∈ extLevel S U 6) (w' : W ∈ extLevel S U 6)
    (vt : V ≠ T) (wt : W ≠ T) (diff : V ≠ W)
    (lv : 1 ≤ w B V) (uv : w B V ≤ 2) (lw : 1 ≤ w B W) (uw : w B W ≤ 2)
    (rest : ∀ Z ∈ extLevel S U 6, Z ≠ T → Z ≠ V → Z ≠ W → w B Z ≤ 1) :
    localSquare S B U ≤ 38 + 2*(w B V+w B W) := by
  have b : (∑ Z ∈ extLevel S U 6, w B Z*w B Z) ≤
      ∑ Z ∈ extLevel S U 6, (w B Z + (if Z = T then 30 else 0) +
        (if Z = V then 2*(w B V-1) else 0) + (if Z = W then 2*(w B W-1) else 0)) := by
    apply sum_le_sum
    intro Z z
    by_cases a : Z = T
    · subst Z; simp [Ne.symm vt,Ne.symm wt,six]
    by_cases c : Z = V
    · subst Z; rcases (show w B V = 1 ∨ w B V = 2 by omega) with e|e <;>
        simp [vt,diff,e]
    by_cases d : Z = W
    · subst Z; rcases (show w B W = 1 ∨ w B W = 2 by omega) with e|e <;>
        simp [wt,Ne.symm diff,e]
    have nn := w_nonneg L (mem_filter.mp z).1
    have low := rest Z z a c d
    rcases (show w B Z = 0 ∨ w B Z = 1 by omega) with e|e <;> simp [a,c,d,e]
  simp only [sum_add_distrib,sum_w L,hg,sum_ite_eq',ht,v,w',ite_true] at b
  change (∑ Z ∈ extLevel S U 6, w B Z*w B Z) ≤ _
  omega

theorem pair_budget (L : Link S B U) {T V W : Finset α} (hg : g B U = 3)
    (ht : T ∈ extLevel S U 6) (six : w B T = 6)
    (v : V ∈ extLevel S U 6) (w' : W ∈ extLevel S U 6)
    (vt : V ≠ T) (wt : W ≠ T) (diff : V ≠ W)
    (uv : w B V ≤ 2) (uw : w B W ≤ 2)
    (A : Finset (Finset α)) (sub : A ⊆ (extLevel S U 6).erase T)
    (one : ∀ Y ∈ A, w B Y = 1) :
    ((A ∩ {V,W}).card : ℤ) ≤ 4 - (w B V+w B W) ∧
    (A.card : ℤ) ≤ 10 - 2*(w B V+w B W) := by
  have bb : ((A ∩ {V,W}).card : ℤ) ≤ 4 - (w B V+w B W) := by
    have c : ((A ∩ {V,W}).card : ℤ) =
        ∑ Y ∈ ({V,W} : Finset (Finset α)), if Y ∈ A then (1:ℤ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have e : A ∩ {V,W} = ({V,W} : Finset (Finset α)).filter (· ∈ A) := by
        ext Z; simp [and_comm]
      rw [e]
    rw [c,sum_insert (by simpa using diff),sum_singleton]
    split
    next a =>
      have h := one V a
      split
      next b => have := one W b; omega
      next => omega
    next =>
      split
      next b => have := one W b; omega
      next => omega
  refine ⟨bb,?_⟩
  let E := (extLevel S U 6).erase T
  let Q : Finset (Finset α) := {V,W}
  have qe : Q ⊆ E := by
    intro Y y
    simp only [Q,mem_insert,mem_singleton] at y
    rcases y with rfl|rfl
    · exact mem_erase.mpr ⟨vt,v⟩
    · exact mem_erase.mpr ⟨wt,w'⟩
  have rem : (∑ Y ∈ E \ Q, w B Y) + (w B V + w B W) = 6 := by
    have h := sum_sdiff qe (f:=w B)
    have e := sum_erase_add _ (w B) ht
    rw [sum_w L,hg,six] at e
    have c : (∑ Y ∈ E, w B Y) = 6 := by unfold E; omega
    rw [c] at h
    unfold Q at *
    rw [sum_insert (by simpa using diff),sum_singleton] at h
    exact h
  have sub' : A \ Q ⊆ E \ Q := fun Y h => mem_sdiff.mpr
    ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have count : ((A \ Q).card : ℤ) ≤ ∑ Y ∈ E \ Q, w B Y := by
    have e : (∑ Y ∈ A \ Q, w B Y) = ((A \ Q).card:ℤ) := by
      rw [sum_congr (show A \ Q=A \ Q from rfl)
        (show ∀ Y ∈ A \ Q, w B Y = (1:ℤ) from fun Y h => one Y (mem_sdiff.mp h).1),
        sum_const,nsmul_eq_mul,mul_one]
    rw [← e]
    exact sum_le_sum_of_subset_of_nonneg sub' fun Y h _ =>
      w_nonneg L (mem_filter.mp (mem_erase.mp (mem_sdiff.mp h).1).2).1
  have c := card_sdiff_add_card_inter A Q
  change ((A ∩ Q).card : ℤ) ≤ _ at bb
  omega

theorem paired_three {M : Finset (Finset α)} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (hg : g B U = 3)
    {T : Finset α} (tm : T ∈ M) (six : w B T = 6)
    {D : Finset α} (hd : D ∈ extLevel S T 8) (high : 2 ≤ degree B D) :
    183736*u + (∑ V ∈ M, f V) ≤ scaledCost S B U := by
  have ht := m.sub tm
  have mark := m.large T tm (Or.inr six)
  obtain ⟨V,v,W,w',vt,wt,diff,exts,vd,wd⟩ := choose_pair_extensions L ht hd
  obtain ⟨d,td⟩ := mem_filter.mp hd
  have ud := Finset.Subset.trans (mem_filter.mp ht).2 td
  have cd := (mem_powersetCard.mp d).2
  obtain ⟨dv,dw,lv,uv,lw,uw,rest⟩ :=
    outside_shape L ht hg mark six v w' vt wt diff td vd wd high
  have sq := shape_square L hg ht six v w' vt wt diff lv uv lw uw rest
  obtain ⟨one,bill,eq,small⟩ := marked3_basic L m hg tm six
  have sub : M.erase T ⊆ (extLevel S U 6).erase T := fun Y h =>
    mem_erase.mpr ⟨(mem_erase.mp h).1,m.sub (mem_erase.mp h).2⟩
  obtain ⟨inside,marked⟩ := pair_budget L hg ht six v w' vt wt diff uv uw _ sub one
  have card : (((smallSet B M).filter (· ⊆ D)).card : ℤ) ≤ 4 - (w B V+w B W) := by
    rw [small]
    have inc : (M.erase T).filter (· ⊆ D) ⊆ M.erase T ∩ {V,W} := by
      intro Z hz
      obtain ⟨a,b⟩ := mem_filter.mp hz
      obtain ⟨ne,z⟩ := mem_erase.mp a
      obtain ⟨s,u⟩ := mem_filter.mp (m.sub z)
      have zz : Z ∈ extLevel D U 6 := mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨b,(mem_powersetCard.mp s).2⟩,u⟩
      rw [exts,mem_insert] at zz
      exact mem_inter.mpr ⟨a,zz.resolve_left ne⟩
    have bound := card_le_card inc
    omega
  have price := m.cap T tm
  rw [six,show fee 6 = 1407600 by decide] at price
  have cc : scaledCost S B U = 9322800 - 178571*localSquare S B U +
      136000*n B U 2 + 267750*n B U 3 := by rw [scaledCost,hg]; rfl
  have dd : degree B D = 2 := by
    have h := degree_anti B (union_subset td vd)
    omega
  have a := augmented_refund L M m.sub m.paired ud cd
    (267750-68000*(4-(w B V+w B W))) (by omega)
  rw [eq,dd,mul_comm (267750-68000*(4-(w B V+w B W)))] at a
  have n2 := n_nonneg B U 2
  by_cases h : w B V + w B W = 4
  · have p := pair_three_high L ht hg six v w' diff td vd wd high dv dw (by omega) (by omega)
    omega
  · omega

theorem small_complete {M : Finset (Finset α)} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f)
    (unpaired : ∀ T ∈ M, w B T = 6 → (∀ D ∈ extLevel S T 8, degree B D ≤ 1) → f T ≤ 545768)
    (lo : 1 ≤ g B U) (hi : g B U ≤ 6)
    (o1 : g B U = 1 → ∀ T ∈ extLevel S U 6, w B T ≠ 4)
    (o2 : g B U = 2 → ∀ T ∈ extLevel S U 6, w B T ≠ 6) :
    183736*u + (∑ T ∈ M, f T) ≤ balance S B U := by
  by_cases ex : g B U = 3 ∧ 0 < (sixes B M).card
  · obtain ⟨T,t⟩ := card_pos.mp ex.2
    obtain ⟨tm,h⟩ := mem_filter.mp t
    apply le_trans _ (credit_early L (by omega))
    by_cases d : ∃ D ∈ extLevel S T 8, 2 ≤ degree B D
    · obtain ⟨D,hd,b⟩ := d
      exact paired_three L m ex.1 tm h hd b
    · exact cheap_three L m ex.1 tm h (unpaired T tm h (fun D hd => by
        by_contra n
        exact d ⟨D,hd,by omega⟩))
  · exact ordinary_low L m lo hi o1 o2 (by omega)


def weak (X Y : Finset α) : ℤ := if (X ∩ Y).card ≤ 6 then 1 else 0

def incidentBad (B : Finset (Finset α)) (U T : Finset α) :=
  ∑ Y ∈ src B U \ src B T, ∑ X ∈ src B T, weak X Y

theorem src_sub (B : Finset (Finset α)) {T : Finset α} (s : U ⊆ T) :
    src B T ⊆ src B U := fun _ h =>
  mem_filter.mpr ⟨(mem_filter.mp h).1,Finset.Subset.trans s (mem_filter.mp h).2⟩

theorem src_card (B : Finset (Finset α)) (T : Finset α) :
    ((src B T).card : ℤ) = degree B T := (degree_card _ _).symm

theorem counted_at (B : Finset (Finset α)) (T V : Finset α) :
    (∑ X ∈ src B T, if V ⊆ X then (1:ℤ) else 0) = degree B (T ∪ V) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,degree_card]
  have e : (src B T).filter (V ⊆ ·) = B.filter (T ∪ V ⊆ ·) := by
    ext X
    simp only [src,mem_filter,union_subset_iff,and_assoc]
  rw [e]

theorem weak_lower (L : Link S B U) {T Y : Finset α} (ht : T ∈ extLevel S U 6)
    (hm : largeMark S B T) (hy : Y ∈ src B U \ src B T) :
    w B T + 2 ≤ 2 * ∑ X ∈ src B T, weak X Y := by
  obtain ⟨ys,no⟩ := mem_sdiff.mp hy
  obtain ⟨yb,uy⟩ := mem_filter.mp ys
  obtain ⟨yS,cy⟩ := mem_powersetCard.mp (L.fit yb)
  have cu := (mem_powersetCard.mp L.face).2
  have sub : extLevel Y U 6 ⊆ (extLevel S U 6).erase T := by
    intro V hv
    obtain ⟨v,uv⟩ := mem_filter.mp hv
    obtain ⟨vy,cv⟩ := mem_powersetCard.mp v
    exact mem_erase.mpr ⟨fun e => no (mem_filter.mpr ⟨yb,e ▸ vy⟩),
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Finset.Subset.trans vy yS,cv⟩,uv⟩⟩
  have inj : Set.InjOn (fun V => T ∪ V) ↑(extLevel Y U 6) :=
    fun _ hv _ hw e => anchor_inj L ht (sub hv) (sub hw) e
  have si : (extLevel Y U 6).image (fun V => T ∪ V) ⊆ extLevel S T 7 := by
    intro D hd
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hd
    exact (coextension L ht (sub hv)).1
  have used : (∑ D ∈ (extLevel Y U 6).image (fun V => T ∪ V), max 0 (degree B D-1)) ≤
      ∑ D ∈ extLevel S T 7, max 0 (degree B D-1) :=
    sum_le_sum_of_subset_of_nonneg si (fun _ _ _ => le_max_left _ _)
  rw [sum_image inj] at used
  have cnt : (extLevel Y U 6).card = 4 := by
    rw [extLevel,card_filter_powersetCard_subset U Y 6 uy (by omega),cu,cy]; decide
  have hits : (∑ V ∈ extLevel Y U 6, degree B (T ∪ V)) ≤ w B T := by
    have h : (∑ V ∈ extLevel Y U 6, degree B (T ∪ V)) ≤
        ∑ V ∈ extLevel Y U 6, (1 + max 0 (degree B (T ∪ V)-1)) :=
      sum_le_sum fun V _ => by omega
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,cnt] at h
    have b := mark_budget L ht hm
    omega
  have basic : (∑ _X ∈ src B T, (2:ℤ)) ≤
      ∑ X ∈ src B T, (2 * weak X Y + ∑ V ∈ extLevel Y U 6, if V ⊆ X then (1:ℤ) else 0) := by
    apply sum_le_sum
    intro X hx
    obtain ⟨xb,tx⟩ := mem_filter.mp hx
    have sub' : U ⊆ X ∩ Y :=
      fun _ h => mem_inter.mpr ⟨tx ((mem_filter.mp ht).2 h),uy h⟩
    have cut : (extLevel Y U 6).filter (· ⊆ X) = extLevel (X ∩ Y) U 6 := by
      ext V
      simp only [extLevel,mem_filter,mem_powersetCard]
      constructor
      · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩
        exact ⟨⟨fun _ t => mem_inter.mpr ⟨d t,a t⟩,b⟩,c⟩
      · rintro ⟨⟨a,b⟩,c⟩
        exact ⟨⟨⟨Finset.Subset.trans a inter_subset_right,b⟩,c⟩,Finset.Subset.trans a inter_subset_left⟩
    rw [← sum_filter,cut,sum_const,nsmul_eq_mul,mul_one,extLevel,
      card_filter_powersetCard_subset U (X ∩ Y) 6 sub' (by omega),cu,
      show 6-5=1 by decide,Nat.choose_one_right,weak]
    split <;> omega
  rw [sum_const,nsmul_eq_mul,src_card,sum_add_distrib,← mul_sum,sum_comm] at basic
  simp only [counted_at] at basic
  unfold w at hits ⊢
  omega

theorem incident_lower (L : Link S B U) {T : Finset α} (ht : T ∈ extLevel S U 6)
    (hm : largeMark S B T) :
    (w B T + 2) * (degree B U - degree B T) ≤ 2*incidentBad B U T := by
  have b := sum_le_sum fun Y (hy : Y ∈ src B U \ src B T) => weak_lower L ht hm hy
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (src_sub B (mem_filter.mp ht).2),← mul_sum] at b
  have z : (((src B U).card - (src B T).card : ℕ):ℤ) = degree B U - degree B T := by
    rw [Nat.cast_sub (card_le_card (src_sub B (mem_filter.mp ht).2)),src_card,src_card]
  rw [z,mul_comm] at b
  exact b

def N (B : Finset (Finset α)) (U : Finset α) := n B U 0 + n B U 1

theorem weak_sum (L : Link S B U) :
    (∑ X ∈ src B U, ∑ Y ∈ src B U, weak X Y) = N B U := by
  unfold src N n localPairs
  simp only [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro X _
  by_cases ux : U ⊆ X
  · rw [ite_eq_left ux]
    apply sum_congr rfl
    intro Y _
    by_cases uy : U ⊆ Y
    · have u : U ⊆ X ∩ Y := fun _ h => mem_inter.mpr ⟨ux h,uy h⟩
      have c := card_le_card u
      rw [(mem_powersetCard.mp L.face).2] at c
      simp only [weak,uy,u,true_and,ite_true]
      split <;> split <;> split <;> omega
    · have no : ¬ U ⊆ X ∩ Y := fun h => uy (Finset.Subset.trans h inter_subset_right)
      simp [uy,no]
  · rw [ite_eq_right ux]
    symm
    apply sum_eq_zero
    intro Y _
    have no : ¬ U ⊆ X ∩ Y := fun h => ux (Finset.Subset.trans h inter_subset_left)
    simp [no]

theorem incident_pair (B : Finset (Finset α)) (U T : Finset α) (ut : U ⊆ T) :
    incidentBad B U T =
    ∑ Y ∈ src B U, ∑ X ∈ src B U, if T ⊆ X ∧ ¬T ⊆ Y then weak X Y else 0 := by
  have equal : (src B U).filter (T ⊆ ·) = src B T := by
    ext X
    simp only [src,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,Finset.Subset.trans ut h.2⟩,h.2⟩⟩
  have cut : src B U \ src B T = (src B U).filter (fun Y => ¬T ⊆ Y) := by
    ext Y
    simp only [src,mem_filter,mem_sdiff]
    tauto
  rw [incidentBad,cut,sum_filter]
  apply sum_congr rfl
  intro Y _
  by_cases h : T ⊆ Y
  · simp [h]
  · simp only [h,not_false_eq_true,and_true,ite_true]
    rw [← sum_filter,equal]

theorem incident_sum (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6) :
    (∑ T ∈ M, incidentBad B U T) ≤ 4*n B U 0 + 3*n B U 1 := by
  have e : (∑ T ∈ M, incidentBad B U T) =
      ∑ T ∈ M, ∑ Y ∈ src B U, ∑ X ∈ src B U, if T ⊆ X ∧ ¬T ⊆ Y then weak X Y else 0 :=
    sum_congr rfl fun T t => incident_pair B U T (mem_filter.mp (sub t)).2
  have by_pair (i : ℕ) : n B U i =
      ∑ Y ∈ src B U, ∑ X ∈ src B U, if (X ∩ Y).card = 5+i then (1:ℤ) else 0 := by
    rw [sum_comm]
    unfold src n localPairs
    simp only [sum_filter]
    apply sum_congr rfl
    intro X _
    by_cases ux : U ⊆ X
    · rw [ite_eq_left ux]
      apply sum_congr rfl
      intro Y _
      by_cases uy : U ⊆ Y
      · have h : U ⊆ X ∩ Y := fun _ a => mem_inter.mpr ⟨ux a,uy a⟩
        simp [h,uy]
      · have h : ¬ U ⊆ X ∩ Y := fun a => uy (Finset.Subset.trans a inter_subset_right)
        simp [h,uy]
    · rw [ite_eq_right ux]
      apply sum_eq_zero
      intro Y _
      exact ite_eq_right fun a => ux (Finset.Subset.trans a.1 inter_subset_left)
  rw [e,sum_comm,by_pair 0,by_pair 1]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro Y hy
  rw [sum_comm]
  apply sum_le_sum
  intro X hx
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have xu := (mem_filter.mp hx).2
  have cx := (mem_powersetCard.mp (L.fit (mem_filter.mp hx).1)).2
  have yu := (mem_filter.mp hy).2
  have uu : U ⊆ X ∩ Y := fun _ h => mem_inter.mpr ⟨xu h,yu h⟩
  have cu := (mem_powersetCard.mp L.face).2
  have inc : M.filter (fun T => T ⊆ X ∧ ¬T ⊆ Y) ⊆ extLevel X U 6 \ extLevel (X ∩ Y) U 6 := by
    intro T ht
    obtain ⟨a,b,c⟩ := mem_filter.mp ht
    obtain ⟨s,u⟩ := mem_filter.mp (sub a)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨b,(mem_powersetCard.mp s).2⟩,u⟩,?_⟩
    intro h
    exact c (Finset.Subset.trans (mem_powersetCard.mp (mem_filter.mp h).1).1 inter_subset_right)
  have cut : extLevel (X ∩ Y) U 6 ⊆ extLevel X U 6 := by
    intro T ht
    obtain ⟨h,u⟩ := mem_filter.mp ht
    obtain ⟨s,c⟩ := mem_powersetCard.mp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Finset.Subset.trans s inter_subset_left,c⟩,u⟩
  have bound := card_le_card inc
  rw [card_sdiff_of_subset cut,extLevel,extLevel,
    card_filter_powersetCard_subset U X 6 xu (by omega),
    card_filter_powersetCard_subset U (X ∩ Y) 6 uu (by omega),cu,cx,
    show 6-5=1 by decide,Nat.choose_one_right,Nat.choose_one_right] at bound
  have lo := card_le_card uu
  unfold weak
  split <;> split <;> split <;> omega

theorem paid (L : Link S B U) (M : Finset (Finset α)) (sub : M ⊆ extLevel S U 6)
    (s : ℤ) (hs : 0 ≤ s) (top : s ≤ 42571)
    (localPay : ∀ T ∈ M, 3*fee (w B T) ≤ (42571-s)*incidentBad B U T) :
    bill B M + s*N B U ≤ penalty B U := by
  have b := sum_le_sum localPay
  rw [← mul_sum, ← mul_sum] at b
  have c := mul_le_mul_of_nonneg_left (incident_sum L M sub) (show 0 ≤ 42571-s by omega)
  have v := mul_nonneg hs (n_nonneg B U 0)
  have p := n_nonneg B U 0
  rw [sub_mul 42571 s (4*n B U 0 + 3*n B U 1),mul_add s,mul_left_comm s 4,mul_left_comm s 3] at c
  unfold penalty N bill
  rw [mul_add s]
  omega

theorem large_enough (L : Link S B U) (lo : 32 ≤ g B U)
    {T : Finset α} (ht : T ∈ extLevel S U 6) (hm : largeMark S B T) :
    3*fee (w B T) ≤ 42571*incidentBad B U T := by
  have h := incident_lower L ht hm
  have d : degree B U = g B U + 5 := by unfold g; omega
  have t : degree B T = w B T + 1 := by unfold w; omega
  rw [d,t] at h
  rcases hm.1 with h4 | h6
  · rw [h4] at h ⊢
    rw [show fee 4 = 918680 by decide]
    omega
  · rw [h6] at h ⊢
    rw [show fee 6 = 1407600 by decide]
    omega

def weak4 (X Y : Finset α) : ℕ := if (X ∩ Y).card ≤ 1 then 1 else 0

theorem res_bad_entry (L : Link S B U) {X Y : Finset α} (x : X ∈ src B U) (y : Y ∈ src B U) :
    (weak4 (X \ U) (Y \ U) : ℤ) = weak X Y := by
  have sub : U ⊆ X ∩ Y := fun _ h =>
    mem_inter.mpr ⟨(mem_filter.mp x).2 h,(mem_filter.mp y).2 h⟩
  have cut : (X \ U) ∩ (Y \ U) = (X ∩ Y) \ U := by ext t; simp; tauto
  rw [weak4,weak,cut,card_sdiff_of_subset sub,(mem_powersetCard.mp L.face).2]
  split <;> split <;> omega

theorem res_bad (L : Link S B U) :
    ((∑ X ∈ res B U, ∑ Y ∈ res B U, weak4 X Y : ℕ):ℤ) = N B U := by
  rw [← weak_sum L,res,sum_image (proj_inj B U)]
  simp only [sum_image (proj_inj B U),Nat.cast_sum]
  exact sum_congr rfl fun X hx => sum_congr rfl fun Y hy => res_bad_entry L hx hy

theorem res_avoid (L : Link S B U) {x : α} (h : x ∈ S \ U) :
    (∑ Y ∈ res B U \ (res B U).filter (x ∈ ·), ∑ X ∈ (res B U).filter (x ∈ ·),
      (weak4 X Y : ℤ)) = incidentBad B U (insert x U) := by
  have eq : res B U \ (res B U).filter (x ∈ ·) = (res B U).filter (x ∉ ·) := by
    ext Y
    simp only [mem_sdiff,mem_filter]
    tauto
  rw [eq,sum_filter,incident_pair B U _ (subset_insert _ _),res,sum_image (proj_inj B U)]
  apply sum_congr rfl
  intro Y hy
  rw [sum_filter,sum_image (proj_inj B U)]
  have no := (mem_sdiff.mp h).2
  have uy := (mem_filter.mp hy).2
  by_cases xy : x ∈ Y
  · simp [xy,no,insert_subset_iff.mpr ⟨xy,uy⟩]
  · rw [ite_eq_left (by simp [xy])]
    apply sum_congr rfl
    intro X hx
    have ux := (mem_filter.mp hx).2
    simp only [insert_subset_iff,ux,uy,xy,mem_sdiff,no,and_true,not_false_eq_true,
      res_bad_entry L hx hy]

def SmallAvoid (S : Finset α) (B M : Finset (Finset α)) (U : Finset α) : Prop :=
  ∀ x ∈ support S B M U,
    let A := res B U
    let F := A.filter (x ∈ ·)
    (A.card : ℤ) - (if F.card = 2 then 17 else 3) ≤
      ∑ Y ∈ A \ F, ∑ X ∈ F, (weak4 X Y : ℤ)

theorem pay_high {M : Finset (Finset α)} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (av : SmallAvoid S B M U) (lo : 62 ≤ g B U) :
    bill B M ≤ penalty B U := by
  have b := paid L M m.sub 0 (by decide) (by decide) (by
    intro T t
    by_cases big : w B T = 4 ∨ w B T = 6
    · exact large_enough L (by omega) (m.sub t) (m.large T t big)
    have a := m.allowed T t
    have sm : w B T = 1 ∨ w B T = 2 := by omega
    obtain ⟨x,xs,rfl⟩ := extension_one L (m.sub t)
    have e := av x (mem_filter.mpr ⟨xs,mem_filter.mpr ⟨t,sm⟩⟩)
    dsimp only at e
    rw [res_avoid L xs,res_card] at e
    have d := (point_proj B xs).2
    have high : 67 ≤ degree B U := by unfold g at lo; omega
    rcases sm with h|h
    · rw [h,show fee 1 = 234600 by decide]
      omega
    · rw [h,show fee 2 = 545768 by decide]
      unfold w at h
      split at e <;> omega)
  simpa using b

theorem high_complete {M : Finset (Finset α)} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (av : SmallAvoid S B M U) (lo : 62 ≤ g B U) :
    183736*u + (∑ T ∈ M, f T) ≤ balance S B U := by
  have b := pay_high L m av lo
  have cap : (∑ T ∈ M, f T) ≤ bill B M := sum_le_sum m.cap
  by_cases hi : 180 ≤ g B U
  · have e := tail_rounded L hi u m.groups
    omega
  · have e := midTail L lo (by omega) u m.groups
    omega

structure Witness (S : Finset α) (B : Finset (Finset α)) (U : Finset α) (t : ℕ) : Prop where
  actual : 12 < t → ∃ D ∈ extLevel S U 8, degree B D = t

theorem withRebate (L : Link S B U) {x t : ℕ} (hg : g B U = x) (r : Witness S B U t) :
    scaledCost S B U + fixCredit x + rebate x t ≤ balance S B U := by
  unfold rebate
  split
  next h =>
    obtain ⟨D, hd, eq⟩ := r.actual h
    have a := effective_plus L (D:=D) (mem_filter.mpr ⟨hd,by omega⟩)
    rw [hg,eq] at a
    exact a
  next =>
    rw [add_zero,← hg]
    exact effective_basic L

structure Unmarked (S : Finset α) (B : Finset (Finset α)) (U : Finset α)
    (x t u : ℕ) : Prop extends Witness S B U t where
  mt : 12 ≤ t
  top : t ≤ 17
  fit : t ≤ x+5
  notall : t = x+5 → 17 ≤ t
  triple : 12 < t → t+3*u ≤ x+5
  edges : n B U 3 ≤ edgeCap (x+5) t u
  fourteen : x = 10 → t = 14 → 28 ≤ N B U
  shallow : x = 10 → t = 12 ∨ t = 13 → 18 ≤ N B U ∨ n B U 3 ≤ if t = 12 then 140 else 156

theorem zero_corr (L : Link S B U) {x t u : ℕ} (r : Unmarked S B U x t u)
    (hg : g B U = x) :
    H x (edgeCap (x+5) t u) + correction x t (edgeCap (x+5) t u) ≤ scaledCost S B U := by
  have b := H_bound L (n B U 3) le_rfl
  rw [hg] at b
  have c := r.edges
  have a := n_nonneg B U 0
  have d := n_nonneg B U 1
  have z : 42571*N B U ≤ penalty B U := by unfold N penalty; omega
  have zp : 0 ≤ penalty B U := by unfold penalty; omega
  generalize edgeCap (x+5) t u = v at c ⊢
  unfold correction H
  unfold H at b
  split
  next hx =>
    split
    next ht => have := r.fourteen hx ht; omega
    next =>
      split
      next ht =>
        have := r.shallow hx ht
        by_cases h : t = 12
        · rw [ite_eq_left h] at this ⊢; omega
        · rw [ite_eq_right h] at this ⊢; omega
      next => omega
  next => omega

theorem noSmall_complete {M : Finset (Finset α)} {x t u : ℕ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (hg : g B U = x)
    (lo : 10 ≤ x) (hi : x ≤ 61) (r : Unmarked S B U x t u)
    (only : ∀ T ∈ M, 32 ≤ x ∧ (w B T = 4 ∨ w B T = 6)) :
    183736*(u:ℤ) + (∑ T ∈ M, f T) ≤ balance S B U := by
  have groups := m.groups
  unfold g at hg
  have a := noSmallArithmetic x t u lo hi r.mt r.top r.fit r.notall (by omega) r.triple
  have q := withRebate L hg r.toWitness
  have y := H_bound L _ r.edges
  rw [show g B U = (x:ℤ) from hg] at y
  have zc := zero_corr L r hg
  generalize edgeCap (x+5) t u = v at a y zc
  by_cases hx : x = 10
  · have em : M = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro T ht; have := (only T ht).1; omega)
    rw [em,sum_empty]
    omega
  · have z := paid L M m.sub 0 (by decide) (by decide) (by
      intro T ht
      obtain ⟨low,k⟩ := only T ht
      simpa using large_enough L (by unfold g; omega) (m.sub ht) (m.large T ht k))
    have c : (∑ T ∈ M, f T) ≤ bill B M := sum_le_sum m.cap
    simp only [correction,ite_eq_right hx] at a
    omega

def J (B M : Finset (Finset α)) := ∑ T ∈ smallSet B M, degree B T

def touched (S : Finset α) (B M : Finset (Finset α)) (U : Finset α) :=
  (res B U).filter fun X => (X ∩ support S B M U).Nonempty

structure SmallData (S : Finset α) (B M : Finset (Finset α)) (U : Finset α)
    (x l : ℕ) : Prop where
  card : (touched S B M U).card = l
  labels : 6 ≤ x+5-l → (support S B M U).card ≤ 14
  rows : ∀ X ∈ touched S B M U, 2 ≤ (X ∩ support S B M U).card
  bad : (x+5-l)*((∑ X ∈ touched S B M U, (X ∩ support S B M U).card) - 2*l) ≤
    (N B U).toNat
  two : ∀ a ∈ support S B M U, ((res B U).filter (a ∈ ·)).card = 3 →
    2*(x+2) ≤ (N B U).toNat

structure SmallEdges (S : Finset α) (B M : Finset (Finset α)) (U : Finset α)
    (x l t u : ℕ) : Prop extends Witness S B U t, SmallData S B M U x l where
  mt : 12 ≤ t
  top : t ≤ 15
  fit : 12 < t → t+l+3*u ≤ x+5
  edges : n B U 3 ≤ (R (x+5-l) t : ℤ) + l
  coarse : n B U 3 ≤ (R (x+5-l) 15 : ℤ) + l

theorem support_map {M : Finset (Finset α)} (L : Link S B U) (sub : M ⊆ extLevel S U 6) :
    (support S B M U).image (fun a => insert a U) = smallSet B M ∧
    Set.InjOn (fun a => insert a U) ↑(support S B M U) := by
  constructor
  · ext T
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ha).2
    · intro ht
      obtain ⟨a,ha,rfl⟩ := extension_one L (sub (mem_filter.mp ht).1)
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,ht⟩,rfl⟩
  · intro a ha b hb eq
    change insert a U = insert b U at eq
    have t : a ∈ insert b U := by rw [← eq]; exact mem_insert_self a U
    exact (mem_insert.mp t).resolve_right (mem_sdiff.mp (mem_filter.mp ha).1).2

theorem touch_sum {M : Finset (Finset α)} (L : Link S B U) (sub : M ⊆ extLevel S U 6) :
    J B M = (∑ X ∈ touched S B M U, ((X ∩ support S B M U).card : ℤ)) := by
  obtain ⟨em,inj⟩ := support_map L sub
  unfold J
  rw [← em,sum_image inj]
  calc
    _ = ∑ a ∈ support S B M U, ∑ X ∈ res B U, if a ∈ X then (1:ℤ) else 0 := by
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_filter,← (point_proj B (mem_filter.mp ha).1).2]
      simp
    _ = ∑ X ∈ res B U, ((X ∩ support S B M U).card : ℤ) := by
      rw [sum_comm]
      refine sum_congr rfl fun X _ => ?_
      rw [← sum_filter,show (support S B M U).filter (· ∈ X) = X ∩ support S B M U from by
        ext a; simp [and_comm]]
      simp
    _ = _ := by
      unfold touched
      rw [sum_filter]
      refine sum_congr rfl fun X _ => ?_
      split
      · rfl
      next e => rw [not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero]

structure SmallBill (B M : Finset (Finset α)) (U : Finset α) (x l : ℤ) : Prop where
  lo : 2*l ≤ J B M
  hi : J B M ≤ 4*l
  units_lo : l ≤ units B (smallSet B M)
  bad : (x+5-l)*(J B M-2*l) ≤ N B U
  sharp : bill B (smallSet B M) ≤ 181923*J B M
  few : bill B (smallSet B M) ≤ (if 6 ≤ x+5-l then 14 else 20)*545768
  alt : 2*(x+2) ≤ N B U ∨ 2*bill B (smallSet B M) ≤ 234600*J B M

theorem small_data {M : Finset (Finset α)} {x l : ℕ} (L : Link S B U)
    (sub : M ⊆ extLevel S U 6) (r : SmallData S B M U x l) (hi : l ≤ x+5) :
    SmallBill B M U x l := by
  have z0 := n_nonneg B U 0
  have z1 := n_nonneg B U 1
  have z : 0 ≤ N B U := by unfold N; omega
  have a := touch_sum L sub
  have b := r.card
  have lo : 2*(l:ℤ) ≤ J B M := by
    rw [a,← b]
    have lb : (∑ _X ∈ touched S B M U, (2:ℤ)) ≤
        (∑ X ∈ touched S B M U, ((X ∩ support S B M U).card:ℤ)) :=
      sum_le_sum fun X h => by have := r.rows X h; omega
    simpa [mul_comm] using lb
  refine ⟨lo,?_,?_,?_,?_,?_,?_⟩
  · rw [a,← b]
    have ub : (∑ X ∈ touched S B M U, ((X ∩ support S B M U).card:ℤ)) ≤
        (∑ _X ∈ touched S B M U, (4:ℤ)) := by
      refine sum_le_sum fun X hx => ?_
      have c := (res_fit L X (mem_filter.mp hx).1).2
      have d : (X ∩ support S B M U).card ≤ X.card := card_le_card inter_subset_left
      omega
    simpa [mul_comm] using ub
  · have c : J B M ≤ 2*units B (smallSet B M) := by
      unfold J units
      rw [mul_sum]
      refine sum_le_sum fun T ht => ?_
      have d := (mem_filter.mp ht).2
      unfold w at d ⊢
      omega
    omega
  · have bad := r.bad
    rw [← Nat.cast_sum] at a
    have e : ((x:ℤ)+5-l)*(J B M-2*l) =
        ((↑((x+5-l)*((∑ X ∈ touched S B M U, (X ∩ support S B M U).card) - 2*l)):ℤ)) := by
      rw [Nat.cast_mul,Nat.cast_sub hi,Nat.cast_sub (by omega : 2*l ≤
        ∑ X ∈ touched S B M U, (X ∩ support S B M U).card)]
      simp [a]
    rw [e]
    omega
  · unfold J bill
    rw [mul_sum]
    refine sum_le_sum fun T ht => ?_
    rcases (mem_filter.mp ht).2 with h|h <;> rw [h] <;> simp [fee] <;> unfold w at h <;> omega
  · have cap : bill B (smallSet B M) ≤ (∑ _T ∈ smallSet B M, (545768:ℤ)) := by
      refine sum_le_sum fun T ht => ?_
      rcases (mem_filter.mp ht).2 with h|h <;> rw [h] <;> decide
    obtain ⟨eq,inj⟩ := support_map L sub
    rw [sum_const,nsmul_eq_mul,← eq,card_image_of_injOn inj,eq] at cap
    split
    next h => have := r.labels (by omega); omega
    next =>
      have c : (support S B M U).card ≤ (S \ U).card := card_le_card (filter_subset _ _)
      rw [card_sdiff_of_subset (mem_powersetCard.mp L.face).1,L.ground,(mem_powersetCard.mp L.face).2] at c
      omega
  · by_cases h : 2*((x:ℤ)+2) ≤ N B U
    · exact Or.inl h
    right
    unfold J bill
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun T ht => ?_
    rcases (mem_filter.mp ht).2 with q|q
    · rw [q]; simp [fee]; unfold w at q; omega
    · obtain ⟨a,ha,rfl⟩ := extension_one L (sub (mem_filter.mp ht).1)
      have f := (point_proj B ha).2
      unfold w at q
      have := r.two a (mem_filter.mpr ⟨ha,ht⟩) (by omega)
      omega

theorem small_payment {B M : Finset (Finset α)} {x l s : ℤ}
    (r : SmallBill B M U x l) (hs : 0 ≤ s) :
    bill B (smallSet B M) ≤ Dsmall l (x+5-l) s + s*N B U := by
  have a := r.lo
  have b := r.hi
  have d := r.sharp
  have f := r.few
  have np : 0 ≤ N B U := by
    have := n_nonneg B U 0
    have := n_nonneg B U 1
    unfold N; omega
  have nn := mul_nonneg hs np
  have bad := mul_le_mul_of_nonneg_left r.bad hs
  rw [← mul_assoc] at bad
  have charge : (181923-s*(x+5-l))*(J B M-2*l) ≤
      max 0 (181923-s*(x+5-l)) * (2*l) := by
    apply le_trans (mul_le_mul_of_nonneg_right (le_max_right 0 _) (by omega : 0 ≤ J B M-2*l))
    exact mul_le_mul_of_nonneg_left (by omega) (le_max_left 0 _)
  rw [sub_mul,mul_comm (max _ _)] at charge
  unfold Dsmall
  rw [mul_add,mul_comm (2*l) 181923]
  omega

theorem sharp_payment {B M : Finset (Finset α)} {x l : ℤ}
    (r : SmallBill B M U x l) (_hi : l ≤ x+5) :
    bill B (smallSet B M) ≤ Zfee x l + 42571*N B U := by
  have a := r.lo
  have p := small_payment r (s:=42571) (by decide)
  have q := r.sharp
  have np : 0 ≤ N B U := by
    have := n_nonneg B U 0
    have := n_nonneg B U 1
    unfold N; omega
  unfold Zfee
  dsimp only
  split
  · by_cases j : J B M = 2*l
    · rcases r.alt with h|h <;> omega
    · have b := r.bad
      have c := mul_le_mul_of_nonneg_left (by omega : 1 ≤ J B M - 2*l) (by omega : 0 ≤ x+5-l)
      rw [mul_one] at c
      have e := mul_le_mul_of_nonneg_left (by omega : 0 ≤ J B M - 2*l - 1)
        (by omega : 0 ≤ 42571*(x+5-l) - 181923)
      rw [mul_zero,sub_mul,mul_sub _ _ 1, mul_one,mul_assoc 42571] at e
      omega
  · exact p

theorem touched_size {M : Finset (Finset α)} {x l : ℕ} (L : Link S B U)
    (hg : g B U = x) (sub : M ⊆ extLevel S U 6) (r : SmallData S B M U x l) :
    l ≤ x+5 ∧ ((smallSet B M).Nonempty → 2 ≤ l) ∧ (¬(smallSet B M).Nonempty → l = 0) := by
  have a := r.card
  refine ⟨?_,?_,?_⟩
  · have c : (touched S B M U).card ≤ (res B U).card := card_le_card (filter_subset _ _)
    have := res_card B U
    unfold g at hg
    omega
  · rintro ⟨T,hT⟩
    obtain ⟨t,ht,rfl⟩ := extension_one L (sub (mem_filter.mp hT).1)
    have small := (mem_filter.mp hT).2
    unfold w at small
    have c := (point_proj B ht).2
    have k : ((res B U).filter (t ∈ ·)).card ≤ (touched S B M U).card := by
      apply card_le_card
      intro X hX
      obtain ⟨hX,e⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨hX,t,mem_inter.mpr ⟨e,mem_filter.mpr ⟨ht,hT⟩⟩⟩
    omega
  · intro h
    have t : touched S B M U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hX
      obtain ⟨x,hx⟩ := (mem_filter.mp hX).2
      exact h ⟨insert x U,(mem_filter.mp (mem_inter.mp hx).2).2⟩
    rw [t,card_empty] at a
    exact a.symm

theorem extra_small {M : Finset (Finset α)} {x l t u : ℕ}
    (r : SmallEdges S B M U x l t u) (groups : 5*u ≤ x+5) :
    smallAdj x l t + 183736*(u:ℤ) ≤ rebate x t + Tfee x := by
  unfold smallAdj rebate Tfee
  by_cases h : 12 < t
  · rw [ite_eq_left h,ite_eq_left (by omega : (12:ℤ) < t)]
    have := r.fit h
    split <;> omega
  · rw [ite_eq_right h,ite_eq_right (by omega : ¬ (12:ℤ) < t)]
    omega

theorem split_bill (B M : Finset (Finset α)) :
    bill B M = bill B (smallSet B M) + bill B (M \ smallSet B M) := by
  unfold bill
  rw [add_comm]; exact (sum_sdiff (show smallSet B M ⊆ M from filter_subset _ _)).symm

theorem slack_case {g1 t f b u v sl raw cost cr bal : ℤ} (groups : g1 ≤ t)
    (cap : f ≤ b) (credit : cost + cr ≤ bal) (costly : raw + u + 44696*sl + b ≤ cost)
    (ord : v ≤ u) (nn : 0 ≤ sl) (h : t - cr ≤ raw + v) :
    g1 + f ≤ bal := by omega

theorem only_small_complete {M : Finset (Finset α)} {x l t u : ℕ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (hg : g B U = x)
    (lo : 11 ≤ x) (hi : x ≤ 31) (r : SmallEdges S B M U x l t u)
    (ne : (smallSet B M).Nonempty) (only : ∀ T ∈ M, w B T = 1 ∨ w B T = 2) :
    183736*(u:ℤ) + (∑ T ∈ M, f T) ≤ balance S B U := by
  have sz := touched_size L hg m.sub r.toSmallData
  have b := small_data L m.sub r.toSmallData sz.1
  have groups : 5*u ≤ x+5 := by have := m.groups; unfold g at hg; omega
  have groups' : 183736*(u:ℤ) ≤ Tfee x := by unfold Tfee; omega
  have cap : (∑ T ∈ M, f T) ≤ bill B (smallSet B M) := by
    rw [show smallSet B M = M from filter_eq_self.mpr only]
    exact sum_le_sum m.cap
  have a := smallArithmetic1 x l t lo hi (sz.2.1 ne) sz.1 r.mt r.top
    (fun h => by have := r.fit h; omega)
  have hh := H_bound L _ r.edges
  rw [hg] at hh
  generalize H x ((R (x+5-l) t : ℤ) + l) = v at a hh
  rcases le_max_iff.mp (show Tfee x - fixCredit x ≤ _ from sub_le_iff_le_add'.mpr a) with h|h
  · have c := sharp_payment b (by have := sz.1; omega)
    have d := withRebate L hg r.toWitness
    have e := extra_small r groups
    have z : 42571*N B U ≤ penalty B U := by
      have := n_nonneg B U 0
      unfold N penalty; omega
    omega
  · have c := effective_basic L
    rw [hg] at c
    have d := small_fill L (smallSet B M) (Subset.trans (filter_subset _ _) m.sub)
      (fun _ ht => (mem_filter.mp ht).2)
    rw [hg] at d
    have e := mul_le_mul_of_nonneg_left b.units_lo
      (by omega : 0 ≤ 44696*((x:ℤ)+2)-272884)
    rw [mul_comm _ (l:ℤ)] at e
    have z : ∀ y : ℤ, 0 ≤ slack ((x:ℤ)+4) (y%((x:ℤ)+4)) := by
      intro y
      exact mul_nonneg (Int.emod_nonneg _ (by omega))
        (sub_nonneg.mpr (Int.emod_lt_of_pos _ (by omega)).le)
    exact slack_case groups' cap c d e (z _) h

theorem mixed_complete {M : Finset (Finset α)} {x l t u : ℕ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (hg : g B U = x)
    (lo : 32 ≤ x) (hi : x ≤ 61) (r : SmallEdges S B M U x l t u)
    (ne : (smallSet B M).Nonempty) :
    183736*(u:ℤ) + (∑ T ∈ M, f T) ≤ balance S B U := by
  have sz := touched_size L hg m.sub r.toSmallData
  have b := small_data L m.sub r.toSmallData sz.1
  have cap : (∑ T ∈ M, f T) ≤ bill B M := sum_le_sum m.cap
  rw [split_bill B M] at cap
  have groups : 183736*(u:ℤ) ≤ Tfee x := by
    have := m.groups; unfold g at hg; unfold Tfee; omega
  have a := smallArithmetic2 x l lo hi (sz.2.1 ne) sz.1
  rw [Nat.cast_sub sz.1,Nat.cast_add,Nat.cast_ofNat] at a
  have hh := H_bound L _ r.coarse
  rw [hg] at hh
  have c := effective_basic L
  rw [hg] at c
  have d := small_payment b (s:=0) (by decide)
  have e := paid L (M \ smallSet B M) (Subset.trans sdiff_subset m.sub) 0
    (by decide) (by decide) (by
    intro T ht
    obtain ⟨ht,nm⟩ := mem_sdiff.mp ht
    have sm : ¬(w B T = 1 ∨ w B T = 2) := fun h => nm (mem_filter.mpr ⟨ht,h⟩)
    have k := m.allowed T ht
    simpa using large_enough L (by omega) (m.sub ht) (m.large T ht (by omega)))
  generalize H x ((R (x+5-l) 15 : ℤ) + l) = v at a hh
  omega

theorem mix_rates (x i : ℕ) (lo : 17 ≤ x) (hi : x ≤ 31) (k : i = 4 ∨ i = 6) :
    let s := largeRate x i
    let q := largeQ x i
    s ≤ 42571 ∧ 6*918680 ≤ (42571-s)*n4 x ∧
      q*918680 ≤ 10000*44696*slack x 4 ∧
      (i = 6 → 6*1407600 ≤ (42571-s)*n6 x ∧ q*1407600 ≤ 10000*44696*slack x 6) := by
  have tab : ∀ a : Fin 15, ∀ b : Bool,
    let x' : ℤ := (a.val:ℤ)+17
    let i' : ℤ := if b then 6 else 4
    let s := largeRate x' i'
    let q := largeQ x' i'
    s ≤ 42571 ∧ 6*918680 ≤ (42571-s)*n4 x' ∧
      q*918680 ≤ 10000*44696*slack x' 4 ∧
      (i' = 6 → 6*1407600 ≤ (42571-s)*n6 x' ∧ q*1407600 ≤ 10000*44696*slack x' 6) := by
      decide +kernel
  let a : Fin 15 := ⟨x-17,by omega⟩
  have e : (a.val:ℤ)+17 = (x:ℤ) := by unfold a; simp; omega
  rcases k with rfl|rfl
  · have := tab a false
    simp only [e, Bool.false_eq_true, ite_false, Nat.cast_ofNat] at this ⊢
    exact ⟨this.1,this.2.1,this.2.2.1,by intro h; omega⟩
  · have := tab a true
    simp only [e, ite_true, Nat.cast_ofNat] at this ⊢
    exact this

theorem mix_finish {cost bal credit due billS billL v p baseLow q : ℤ}
    (fin : cost+credit ≤ bal)
    (first : baseLow*10000 + billS*10000 + q*billL ≤ 10000*cost)
    (second : v+p+billS ≤ cost)
    (qq : 10000 < q)
    (num : 0 ≤ q*(credit-due) + 10000*baseLow + (q-10000)*(v+p)) :
    due+billS+billL ≤ bal := by
  apply le_of_mul_le_mul_left _ (by omega : 0 < q)
  have a := mul_le_mul_of_nonneg_left second (by omega : 0 ≤ q-10000)
  have b := mul_le_mul_of_nonneg_left fin (by omega : 0 ≤ q)
  rw [mul_add (q-10000),sub_mul _ _ billS, sub_mul _ _ cost] at a
  rw [mul_add] at b
  rw [mul_sub] at num
  rw [mul_add,mul_add]
  rw [mul_comm baseLow,mul_comm billS] at first
  omega
theorem weak_nn (X Y : Finset α) : 0 ≤ weak X Y := by unfold weak; split <;> decide

theorem both_orders (L : Link S B U) {T : Finset α} (ut : U ⊆ T) :
    2*incidentBad B U T ≤ N B U := by
  let A := src B T
  let C := src B U \ A
  have sub := src_sub B ut
  have e : (∑ X ∈ A, ∑ Y ∈ C, weak X Y) = incidentBad B U T := by
    rw [sum_comm]
    rfl
  have lower : incidentBad B U T ≤ ∑ Y ∈ C, ∑ X ∈ src B U, weak X Y :=
    sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => weak_nn _ _
  have lower' : (∑ X ∈ A, ∑ Y ∈ C, weak X Y) ≤ ∑ X ∈ A, ∑ Y ∈ src B U, weak X Y :=
    sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => weak_nn _ _
  have flip : (∑ Y ∈ C, ∑ X ∈ src B U, weak X Y) = ∑ Y ∈ C, ∑ X ∈ src B U, weak Y X :=
    sum_congr rfl fun Y _ => sum_congr rfl fun X _ => by rw [weak,weak,inter_comm]
  rw [flip] at lower
  rw [e] at lower'
  rw [← weak_sum L,← sum_sdiff sub]
  unfold C A at *
  omega

theorem dominant {M : Finset (Finset α)} (has : ∃ T ∈ M, w B T = 4 ∨ w B T = 6) :
    ∃ i : ℕ, (i = 4 ∨ i = 6) ∧ (∃ T ∈ M, w B T = i) ∧
      (∀ T ∈ M, w B T = 6 → i = 6) := by
  by_cases k : ∃ T ∈ M, w B T = 6
  · exact ⟨6,Or.inr rfl,k,fun _ _ _ => rfl⟩
  obtain ⟨T,ht,ht'⟩ := has
  refine ⟨4,Or.inl rfl,⟨T,ht,?_⟩,fun V hv p => False.elim (k ⟨V,hv,p⟩)⟩
  exact ht'.resolve_right (fun p => k ⟨T,ht,p⟩)

theorem scaled_fill (L : Link S B U) {x : ℕ} (hg : g B U = x) :
    bare x + 16*44696*x + 44696 * (∑ T ∈ extLevel S U 6, slack x (w B T)) ≤
      scaledCost S B U := by
  have q := cost_slack L
  have p := sum_w L
  rw [hg] at q p
  have b : ∀ t : ℤ, slack ((x:ℤ)+4) t = slack x t + t*4 := by
    intro t
    unfold slack
    rw [show (x:ℤ)+4-t = (x:ℤ)-t+4 by omega,mul_add]
  simp only [b,sum_add_distrib,← sum_mul,p] at q
  omega

theorem scaled_bill {M : Finset (Finset α)} {x i : ℕ} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (hg : g B U = x)
    (lo : 17 ≤ x) (hi : x ≤ 31) (kind : i = 4 ∨ i = 6)
    (big : ∀ T ∈ M, w B T = 6 → i = 6)
    (cap : ∀ T ∈ extLevel S U 6, w B T ≤ g B U) :
    (bare x + 16*44696*x)*10000 + bill B (smallSet B M)*10000 +
      largeQ x i * bill B (M \ smallSet B M) ≤ 10000*scaledCost S B U := by
  have q := scaled_fill L hg
  have r := mix_rates x i lo hi kind
  let F := fun T => 10000*44696*slack x (w B T)
  have z : ∀ T ∈ extLevel S U 6, 0 ≤ F T := by
    intro T ht
    exact mul_nonneg (by decide) (mul_nonneg (w_nonneg L (mem_filter.mp ht).1)
      (sub_nonneg.mpr ((cap T ht).trans hg.le)))
  have a : bill B (smallSet B M)*10000 ≤ ∑ T ∈ smallSet B M, F T := by
    unfold bill
    rw [sum_mul]
    refine sum_le_sum fun T ht => ?_
    unfold F
    rcases (mem_filter.mp ht).2 with h|h <;> rw [h] <;> simp [slack,fee] <;> omega
  have b : largeQ x i * bill B (M \ smallSet B M) ≤ ∑ T ∈ M \ smallSet B M, F T := by
    unfold bill
    rw [mul_sum]
    refine sum_le_sum fun T ht => ?_
    obtain ⟨ht,nm⟩ := mem_sdiff.mp ht
    have sm : ¬(w B T = 1 ∨ w B T = 2) := fun h => nm (mem_filter.mpr ⟨ht,h⟩)
    have c := m.allowed T ht
    unfold F
    rcases (show w B T = 4 ∨ w B T = 6 by omega) with h|h
    · rw [h]; exact r.2.2.1
    · rw [h]; exact (r.2.2.2 (big T ht h)).2
  have d := add_le_add b a
  rw [sum_sdiff (show smallSet B M ⊆ M from filter_subset _ _)] at d
  have c := d.trans (sum_le_sum_of_subset_of_nonneg m.sub (fun T ht _ => z T ht))
  unfold F at c
  rw [← mul_sum] at c
  omega

theorem incident_lower' {T : Finset α} {x : ℕ}
    (L : Link S B U) (hg : g B U = x)
    (ht : T ∈ extLevel S U 6) (hm : largeMark S B T) :
    incident x (w B T) ≤ 2*incidentBad B U T := by
  have a := incident_lower L ht hm
  unfold incident n6 n4
  unfold g at hg
  rcases hm.1 with h|h <;> rw [h] at a ⊢ <;> unfold w at h <;> split <;> omega

theorem big_paid {M : Finset (Finset α)} {x i : ℕ} {u : ℤ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (hg : g B U = x)
    (lo : 17 ≤ x) (hi : x ≤ 31) (kind : i = 4 ∨ i = 6)
    (big : ∀ T ∈ M, w B T = 6 → i = 6) (hs : 0 ≤ largeRate x i) :
    bill B (M \ smallSet B M) + largeRate x i*N B U ≤ penalty B U := by
  have q := mix_rates x i lo hi kind
  apply paid L _ (Subset.trans sdiff_subset m.sub) _ hs q.1
  intro T ht
  obtain ⟨ht,nm⟩ := mem_sdiff.mp ht
  have sm : ¬(w B T = 1 ∨ w B T = 2) := fun h => nm (mem_filter.mpr ⟨ht,h⟩)
  have c := m.allowed T ht
  have k : w B T = 4 ∨ w B T = 6 := by omega
  have a := mul_le_mul_of_nonneg_left (incident_lower' L hg (m.sub ht) (m.large T ht k))
    (sub_nonneg.mpr q.1)
  rw [mul_left_comm _ 2] at a
  rcases k with h|h
  · rw [h] at a ⊢
    have := q.2.1
    simp only [incident,show ¬(4:ℤ) = 6 by decide,ite_false] at a
    rw [show fee 4 = 918680 by decide]
    omega
  · rw [h] at a ⊢
    have := (q.2.2.2 (big T ht h)).1
    simp only [incident,ite_true] at a
    rw [show fee 6 = 1407600 by decide]
    omega

theorem net_bound {M : Finset (Finset α)} {x i u : ℕ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (hg : g B U = x)
    (hv : n B U 3 ≤ vLarge x i)
    (data : (smallSet B M).Nonempty → ∃ l t, SmallEdges S B M U x l t u) :
    ∃ l : ℕ, l ≤ x+5 ∧ l ≠ 1 ∧
      vNet x i l + bill B (smallSet B M) + penalty B U ≤
        scaledCost S B U + max 0 (largeRate x i)*N B U := by
  by_cases ne : (smallSet B M).Nonempty
  · obtain ⟨l,t,r⟩ := data ne
    have sz := touched_size L hg m.sub r.toSmallData
    have lo := sz.2.1 ne
    refine ⟨l,sz.1,by omega,?_⟩
    have b := small_data L m.sub r.toSmallData sz.1
    have c := small_payment b (le_max_left 0 (largeRate x i))
    have d := H_bound L _ (le_min hv r.coarse)
    rw [hg] at d
    unfold vNet
    dsimp only
    rw [ite_eq_right (by omega : l ≠ 0),Nat.cast_sub sz.1,Nat.cast_add,Nat.cast_ofNat]
    exact (show ∀ a b c d e f g : ℤ, a + b ≤ c → d ≤ e + f →
        g = a-e → g + d + b ≤ c + f from by intros; omega) _ _ _ _ _ _ _ d c rfl
  · have h := H_bound L _ hv
    rw [hg] at h
    have nn : 0 ≤ N B U := by
      have := n_nonneg B U 0
      have := n_nonneg B U 1
      unfold N; omega
    refine ⟨0,by omega,by decide,?_⟩
    simp only [vNet,ite_true,not_nonempty_iff_eq_empty.mp ne,bill,sum_empty,add_zero]
    exact h.trans (le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) nn))

theorem net_finish {s q v n billS billL bal cost cr baseLow p inc due : ℤ}
    (credit : cost+cr ≤ bal)
    (num : (if 0 ≤ s then decide (0 ≤ cr-due+v) else
      decide (10000 < q ∧ 0 ≤ q*(cr-due) + 10000*baseLow +
        (q-10000)*(v+42571*inc))) = true)
    (net : v+billS+p ≤ cost + max 0 s*n)
    (pay : 0 ≤ s → billL+s*n ≤ p)
    (scaled : baseLow*10000+billS*10000+q*billL ≤ 10000*cost)
    (incidentPay : 42571*inc ≤ p) : due+billS+billL ≤ bal := by
  split at num
  next hs =>
    have := of_decide_eq_true num
    rw [max_eq_right hs] at net
    have := pay hs
    omega
  next hs =>
    obtain ⟨a,b⟩ := of_decide_eq_true num
    rw [max_eq_left (by omega : s ≤ 0),zero_mul] at net
    exact mix_finish credit scaled (by omega) a b

theorem large_complete {M : Finset (Finset α)} {x u : ℕ} {f : Finset α → ℤ}
    (L : Link S B U) (m : Labels S B M U u f) (hg : g B U = x)
    (lo : 17 ≤ x) (hi : x ≤ 31)
    (has : ∃ T ∈ M, w B T = 4 ∨ w B T = 6)
    (edges : ∀ T ∈ extLevel S U 6, largeMark S B T → n B U 3 ≤ vLarge x (w B T).toNat)
    (data : (smallSet B M).Nonempty → ∃ l t, SmallEdges S B M U x l t u) :
    183736*(u:ℤ) + (∑ T ∈ M, f T) ≤ balance S B U := by
  obtain ⟨i,kind,⟨T,ht,h⟩,big⟩ := dominant has
  have hm := m.large T ht (by omega)
  have e := edges T (m.sub ht) hm
  rw [h,Int.toNat_natCast] at e
  obtain ⟨l,sz,ne,net⟩ := net_bound L m hg e data
  have cap := all_cap L (by omega) (m.sub ht) hm
  have sc := scaled_bill L m hg lo hi kind big cap
  have c := effective_basic L
  rw [hg] at c
  have inc := (incident_lower' L hg (m.sub ht) hm).trans
    (both_orders L (mem_filter.mp (m.sub ht)).2)
  rw [h] at inc
  have pay : 42571*incident x i ≤ penalty B U := by
    have := n_nonneg B U 0
    unfold N at inc
    unfold penalty
    omega
  have z := net_finish c (largeArithmetic x i l lo hi kind sz ne) net
    (big_paid L m hg lo hi kind big) sc pay
  have bound : (∑ T ∈ M, f T) ≤ bill B M := sum_le_sum m.cap
  rw [split_bill B M] at bound
  have groups : 183736*(u:ℤ) ≤ Tfee x := by
    have := m.groups; unfold g at hg; unfold Tfee; omega
  rw [add_assoc] at z
  exact (add_le_add groups bound).trans z
end LocalCost



/-! # Physical transfers for the 25-point cover

The preceding link bounds control what an ordinary face can pay.
Here the transfers are counted on the family of distinct nine-sets.
One unit here is 1/136000 of the unscaled price, except that ticket, revenue,
gap and request are expressed in fifths of a unit.

* Six-member centers: full centers send one debt per exceptional face X to
  the group indexed by X. Two such groups cannot claim the same member.
  Partial centers have at most five debts and at least one recipient.
* Seven-member centers: aggregate within each seven/eight-set D, then sum
  over D. A hard frame is the exact intersection of any two of its blocks;
  thus it can be recovered from either of its marked labels at a receiver.
  This prevents a second charge to the same incidence class.
* For paired centers, use all affordable receiving tickets as a lower bound
  on available capacity; do not forward individual tickets. Both-special
  replacements correspond to mutual missing choices. The symmetric penalty
  in misses counts both orders on non-full neighbors when needed. The
  weighted omitted-edge bound pays these penalties in paired_balance.
  Receivers still get the split price whenever both alternates are ordinary
  and the replacement has degree different from seven. Ticket prices are
  upper bounds on what the aggregate proof uses, not additional debts.
* balance combines the three ledgers. labels exposes the local profile used
  by the independent ordinary-link estimates; exceptional covers all other
  faces. No numerical test or cover enumeration is assumed here. -/

namespace Route
open Finset GlobalCounting LocalCost

variable {α : Type*} [DecidableEq α] {S U V H K X Y M E : Finset α}
  {B : Finset (Finset α)}

def through (B : Finset (Finset α)) (U : Finset α) := B.filter (U ⊆ ·)

lemma th_card (B : Finset (Finset α)) (U : Finset α) :
    ((through B U).card : ℤ) = degree B U := (degree_card B U).symm

lemma th_mono (B : Finset (Finset α)) (h : U ⊆ H) : through B H ⊆ through B U := by
  intro T ht
  obtain ⟨hb,hi⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨hb,h.trans hi⟩

lemma insert_gap (hu : U.card = 5) (hh : H.card = 6) (h : U ⊆ H) :
    ∃ x ∈ H, x ∉ U ∧ H = insert x U := by
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card (show U.card < H.card by omega)
  exact ⟨x,hx,hn,(eq_of_subset_of_card_le (insert_subset hx h)
    (by rw [card_insert_of_notMem hn,hu,hh])).symm⟩

/-- Six-member exception at U with central six-set H. -/
structure Six (S : Finset α) (B : Finset (Finset α)) (U H : Finset α) : Prop where
  link : Link S B U
  hc : H ∈ extLevel S U 6
  five : degree B H = 5
  six : degree B U = 6

lemma Six.unique (a : Six S B U H) (b : Six S B U K) : H = K :=
  unique_center a.link a.hc b.hc (by rw [g,w,a.six,a.five]; decide)
    (by rw [g,w,a.six,b.five]; decide)

lemma Six.sole (a : Six S B U H) (h : X ∈ B) (p : U ⊆ X) (n : ¬ H ⊆ X)
    (h' : Y ∈ B) (p' : U ⊆ Y) (n' : ¬ H ⊆ Y) : X = Y := by
  have c : (through B U \ through B H).card = 1 := by
    rw [card_sdiff_of_subset (th_mono _ (mem_filter.mp a.hc).2)]
    have f := th_card B H
    have s := th_card B U
    rw [a.five] at f
    rw [a.six] at s
    omega
  have m : X ∈ through B U \ through B H :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,p⟩,fun e => n (mem_filter.mp e).2⟩
  have m' : Y ∈ through B U \ through B H :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨h',p'⟩,fun e => n' (mem_filter.mp e).2⟩
  obtain ⟨Z,hz⟩ := card_eq_one.mp c
  rw [hz,mem_singleton] at m m'
  exact m.trans m'.symm

def residual (S : Finset α) (B : Finset (Finset α)) (H : Finset α) :=
  (S \ H) \ ((through B H).biUnion fun T => T \ H)

lemma Six.res (a : Six S B U H) :
    (residual S B H).card = 4 ∧ U ∪ residual S B H ∈ B := by
  obtain ⟨hh,p⟩ := mem_filter.mp a.hc
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
  obtain ⟨us,uc⟩ := mem_powersetCard.mp a.link.face
  let F := residual S B H
  have fs : F ⊆ S \ H := sdiff_subset
  have big : 4 ≤ F.card := by
    have c : (through B H).card = 5 := by
      have q := th_card B H
      rw [a.five] at q
      omega
    have t := card_biUnion_le_card_mul (through B H) (fun T => T \ H) 3 (by
      intro T ht
      obtain ⟨b,j⟩ := mem_filter.mp ht
      rw [card_sdiff_of_subset j, (mem_powersetCard.mp (a.link.fit b)).2,hc])
    rw [c] at t
    have g := card_le_card_sdiff_add_card (s := S \ H) (t := (through B H).biUnion fun T => T \ H)
    rw [card_sdiff_of_subset hs,a.link.ground,hc] at g
    unfold F residual
    omega
  have hit : ∀ x ∈ F, ∃ T ∈ B, U ⊆ T ∧ ¬ H ⊆ T ∧ x ∈ T := by
    intro x hx
    obtain ⟨xs,xh⟩ := mem_sdiff.mp (fs hx)
    have xu : x ∉ U := fun z => xh (p z)
    obtain ⟨T,tb,j⟩ := a.link.cover (insert x U)
      (mem_powersetCard.mpr ⟨insert_subset xs us,by rw [card_insert_of_notMem xu,uc]⟩)
    have xt := j (mem_insert_self x U)
    refine ⟨T,tb,(subset_insert _ _).trans j,fun ht => ?_,xt⟩
    exact (mem_sdiff.mp hx).2
      (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨tb,ht⟩,mem_sdiff.mpr ⟨xt,xh⟩⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨T,b,u,n,_⟩ := hit x hx
  have ft : F ⊆ T := by
    intro y hy
    obtain ⟨Q,q,v,m,r⟩ := hit y hy
    exact (a.sole q v m b u n) ▸ r
  have sub := union_subset u ft
  have d : Disjoint U F := disjoint_left.mpr fun _ l r => (mem_sdiff.mp (fs r)).2 (p l)
  have cu := card_union_of_disjoint d
  have ct := (mem_powersetCard.mp (a.link.fit b)).2
  have le := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨by change F.card = 4; omega,eq.symm ▸ b⟩


def Full (B : Finset (Finset α)) (H : Finset α) : Prop :=
  ∀ V ∈ H.powersetCard 5, degree B V = 6

structure Group (S : Finset α) (B : Finset (Finset α)) (Y X : Finset α) : Prop where
  src : ∃ h ∈ Y, Six S B X (insert h X) ∧ Full B (insert h X) ∧
    Y = insert h (residual S B (insert h X)) ∧ h ∉ X

lemma Six.in_group (a : Six S B X H) (full : Full B H) :
    ∃ Y ∈ S.powersetCard 5, Group S B Y X := by
  obtain ⟨hh,p⟩ := mem_filter.mp a.hc
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
  obtain ⟨h,hH,hX,e⟩ := insert_gap (mem_powersetCard.mp a.link.face).2 hc p
  have hf : h ∉ residual S B H := fun m => (mem_sdiff.mp (mem_sdiff.mp m).1).2 hH
  refine ⟨insert h (residual S B H),mem_powersetCard.mpr ⟨insert_subset (hs hH)
    (fun _ z => (mem_sdiff.mp (mem_sdiff.mp z).1).1),by rw [card_insert_of_notMem hf,a.res.1]⟩,
    ⟨h,mem_insert_self _ _,?_⟩⟩
  rw [← e]
  exact ⟨a,full,rfl,hX⟩

lemma Six.other (a : Six S B X H) (full : Full B H) (v : V ∈ H.powersetCard 5) :
    Six S B V H := by
  obtain ⟨hh,_⟩ := mem_filter.mp a.hc
  obtain ⟨vs,vc⟩ := mem_powersetCard.mp v
  exact ⟨⟨a.link.ground,a.link.fit,mem_powersetCard.mpr
    ⟨vs.trans (mem_powersetCard.mp hh).1,vc⟩,a.link.cover⟩,
    mem_filter.mpr ⟨hh,vs⟩,a.five,full V v⟩

lemma Group.shape (a : Group S B Y X) :
    X ∈ S.powersetCard 5 ∧ Disjoint X Y ∧
    ∀ M ∈ X.powersetCard 4, Y ∪ M ∈ B := by
  obtain ⟨h,_,six,full,eq,n⟩ := a.src
  refine ⟨six.link.face,disjoint_left.mpr ?_,?_⟩
  · intro x hx hy
    rw [eq] at hy
    rcases mem_insert.mp hy with r|r
    · exact n (r ▸ hx)
    · exact (mem_sdiff.mp (mem_sdiff.mp r).1).2 (mem_insert_of_mem hx)
  intro M hm
  obtain ⟨mx,mc⟩ := mem_powersetCard.mp hm
  have v : insert h M ∈ (insert h X).powersetCard 5 :=
    mem_powersetCard.mpr ⟨insert_subset_insert h mx, by
      rw [card_insert_of_notMem (show h ∉ M from fun z => n (mx z)),mc]⟩
  have m := (six.other full v).res.2
  rw [eq]
  have e : insert h (residual S B (insert h X)) ∪ M = insert h M ∪ residual S B (insert h X) := by
    ext e; simp only [mem_union,mem_insert]; tauto
  rw [e]
  exact m

lemma Group.exclusion (a : Group S B Y X) (b : Group S B Y V)
    (m : M ∈ X.powersetCard 4) (n : M ∈ V.powersetCard 4) : X = V := by
  by_contra ne
  obtain ⟨h,hy,u,fu,ey,hx⟩ := a.src
  obtain ⟨k,ky,v,fv,_,kv⟩ := b.src
  obtain ⟨mx,mc⟩ := mem_powersetCard.mp m
  have mv := (mem_powersetCard.mp n).1
  have nx := (mem_powersetCard.mp a.shape.1).2
  have nv := (mem_powersetCard.mp b.shape.1).2
  have gap : ¬ V ⊆ X := fun t => ne (eq_of_subset_of_card_le t (by omega)).symm
  have p : insert h M ∈ (insert h X).powersetCard 5 :=
    mem_powersetCard.mpr ⟨insert_subset_insert h mx,by
      rw [card_insert_of_notMem (show h ∉ M from fun z => hx (mx z)),mc]⟩
  have q : insert k M ∈ (insert k V).powersetCard 5 :=
    mem_powersetCard.mpr ⟨insert_subset_insert k mv,by
      rw [card_insert_of_notMem (show k ∉ M from fun z => kv (mv z)),mc]⟩
  have w := v.other fv q
  have sep : ∀ Z ⊆ Y ∪ X, ¬ insert k V ⊆ Z := by
    intro Z z t
    apply gap
    intro e he
    exact (mem_union.mp (z (t (mem_insert_of_mem he)))).resolve_left
      (disjoint_left.mp b.shape.2.1 he)
  by_cases same : k = h
  · subst k
    exact sep _ (insert_subset (mem_union_left _ hy) subset_union_right)
      (w.unique (u.other fu p)).subset
  let F := residual S B (insert h X)
  have kf : k ∈ F := (mem_insert.mp (ey ▸ ky : k ∈ insert h F)).resolve_left same
  have fy : F ⊆ Y := ey.symm ▸ subset_insert _ _
  have sub : insert k M ⊆ X ∪ F :=
    insert_subset (mem_union_right _ kf) (mx.trans subset_union_left)
  have sub' : insert k M ⊆ Y ∪ M :=
    insert_subset (mem_union_left _ ky) subset_union_right
  have z := w.sole u.res.2 sub
    (sep _ (union_subset subset_union_right (fy.trans subset_union_left)))
    (a.shape.2.2 M m) sub' (sep _ (union_subset subset_union_left (mx.trans subset_union_right)))
  have t : h ∈ X ∪ F := z.symm ▸ mem_union_left M hy
  exact (mem_sdiff.mp (mem_sdiff.mp ((mem_union.mp t).resolve_left hx)).1).2
    (mem_insert_self _ _)


open scoped Classical

noncomputable def groups (S : Finset α) (B : Finset (Finset α)) (Y : Finset α) :=
  (S.powersetCard 5).filter (Group S B Y)

def members (Y X : Finset α) := (X.powersetCard 4).image (fun M => Y ∪ M)

lemma Group.hit (a : Group S B Y X) {T : Finset α} (m : T ∈ members Y X) :
    T ∈ through B Y ∧ T \ Y ∈ X.powersetCard 4 := by
  obtain ⟨M,hm,rfl⟩ := mem_image.mp m
  have d := Disjoint.mono_right (mem_powersetCard.mp hm).1 a.shape.2.1.symm
  rw [union_sdiff_cancel_left d]
  exact ⟨mem_filter.mpr ⟨a.shape.2.2 M hm,subset_union_left⟩,hm⟩

lemma Group.count (a : Group S B Y X) : (members Y X).card = 5 := by
  unfold members
  rw [card_image_of_injOn,card_powersetCard,(mem_powersetCard.mp a.shape.1).2]
  · decide
  intro M hm N hn eq
  have m := Disjoint.mono_right (mem_powersetCard.mp hm).1 a.shape.2.1.symm
  have n := Disjoint.mono_right (mem_powersetCard.mp hn).1 a.shape.2.1.symm
  exact (union_sdiff_cancel_left m).symm.trans
    ((congrArg (fun A => A \ Y) eq).trans (union_sdiff_cancel_left n))

lemma Group.bound (L : Link S B Y) :
    5*((groups S B Y).card : ℤ) ≤ degree B Y ∧
    15*((groups S B Y).card : ℤ) ≤ 4*g B Y := by
  let G := groups S B Y
  let P := G.biUnion (members Y)
  let R := through B Y \ P
  have src : ∀ X ∈ G, Group S B Y X := fun _ a => (mem_filter.mp a).2
  have ok : ∀ T ∈ P, T ∈ through B Y ∧ T \ Y ⊆ G.biUnion id := by
    intro T ht
    obtain ⟨X,hx,m⟩ := mem_biUnion.mp ht
    obtain ⟨u,v⟩ := (src X hx).hit m
    exact ⟨u,fun _ ha => mem_biUnion.mpr ⟨X,hx,(mem_powersetCard.mp v).1 ha⟩⟩
  have count : P.card = G.card * 5 := by
    have pd : (G : Set (Finset α)).PairwiseDisjoint (members Y) := by
      intro X hx V hv ne
      exact disjoint_left.mpr fun _ x v => ne
        ((src X hx).exclusion (src V hv) ((src X hx).hit x).2 ((src V hv).hit v).2)
    rw [show P = G.biUnion (members Y) from rfl,card_biUnion pd,
      sum_congr rfl (show ∀ X ∈ G, (members Y X).card = 5 from fun X x => (src X x).count),
      sum_const,nsmul_eq_mul,Nat.cast_id]
  obtain ⟨ys,yc⟩ := mem_powersetCard.mp L.face
  have pts : S \ Y ⊆ G.biUnion id ∪ R.biUnion (fun T => T \ Y) := by
    intro x hx
    obtain ⟨xs,xy⟩ := mem_sdiff.mp hx
    obtain ⟨T,t,j⟩ := L.cover (insert x Y)
      (mem_powersetCard.mpr ⟨insert_subset xs ys,by rw [card_insert_of_notMem xy,yc]⟩)
    have m := mem_sdiff.mpr ⟨j (mem_insert_self x Y),xy⟩
    by_cases e : T ∈ P
    · exact mem_union_left _ ((ok T e).2 m)
    exact mem_union_right _ (mem_biUnion.mpr ⟨T,mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨t,(subset_insert _ _).trans j⟩,e⟩,m⟩)
  have cg := card_biUnion_le_card_mul G id 5
    (fun X x => le_of_eq (mem_powersetCard.mp (src X x).shape.1).2)
  have cr := card_biUnion_le_card_mul R (fun T => T \ Y) 4 (by
    intro T t
    obtain ⟨tb,j⟩ := mem_filter.mp (mem_sdiff.mp t).1
    rw [card_sdiff_of_subset j,(mem_powersetCard.mp (L.fit tb)).2,yc])
  have bound := (card_le_card pts).trans (card_union_le _ _)
  rw [card_sdiff_of_subset ys,L.ground,yc] at bound
  have part : R.card + P.card = (through B Y).card :=
    card_sdiff_add_card_eq_card (fun T t => (ok T t).1)
  unfold g
  rw [← th_card]
  change 5*(G.card : ℤ) ≤ _ ∧ 15*(G.card : ℤ) ≤ _
  omega


/-- Direct transfer at an ordinary face of a partial six-center. -/
structure Four (S : Finset α) (B : Finset (Finset α)) (Y H : Finset α) : Prop where
  ext : H ∈ extLevel S Y 6
  pay : degree B Y ≠ 6
  source : ∃ U, Six S B U H

lemma Four.info (L : Link S B Y) (a : Four S B Y H) :
    w B H = 4 ∧ (∃ U ∈ H.powersetCard 5, degree B U = 6) ∧
    7 ≤ degree B Y ∧ (degree B Y = 7 → ∀ T ∈ extLevel S Y 6, w B T ≠ 6) := by
  obtain ⟨U,u⟩ := a.source
  have c : w B H = 4 := by rw [w,u.five]; decide
  have bound := sum_cap L a.ext
  rw [c,g] at bound
  have p := a.pay
  refine ⟨c,⟨U,mem_powersetCard.mpr ⟨(mem_filter.mp u.hc).2,
    (mem_powersetCard.mp u.link.face).2⟩,u.six⟩,by omega,?_⟩
  intro h T t e
  have ne : T ≠ H := fun eq => by rw [eq,c] at e; contradiction
  have d := erase_le L a.ext (mem_erase.mpr ⟨ne,t⟩)
  rw [g,h,c,e] at d
  omega

noncomputable def fours (S : Finset α) (B : Finset (Finset α)) (Y : Finset α) :=
  (S.powersetCard 6).filter (Four S B Y)

noncomputable def owes (S : Finset α) (B : Finset (Finset α)) (U : Finset α) : ℤ :=
  if ∃ H, Six S B U H then 1 else 0

noncomputable def partials (S : Finset α) (B : Finset (Finset α)) (H : Finset α) :=
  (S.powersetCard 5).filter (fun U => Six S B U H ∧ ¬Full B H)

lemma charge_full_or_partial (S : Finset α) (B : Finset (Finset α)) (U : Finset α) :
    owes S B U ≤
      (∑ Y ∈ S.powersetCard 5, if U ∈ groups S B Y then (1:ℤ) else 0) +
      ∑ H ∈ S.powersetCard 6, if U ∈ partials S B H then (1:ℤ) else 0 := by
  have k : ∀ (p : Prop) [Decidable p], 0 ≤ (if p then (1:ℤ) else 0) := fun _ _ => by split <;> decide
  have e := sum_nonneg (s := S.powersetCard 5)
    (fun Y _ => k (U ∈ groups S B Y))
  have f := sum_nonneg (s := S.powersetCard 6)
    (fun H _ => k (U ∈ partials S B H))
  unfold owes
  split
  · next p =>
      obtain ⟨H,a⟩ := p
      by_cases h : Full B H
      · obtain ⟨Y,y,gp⟩ := a.in_group h
        have m : U ∈ groups S B Y := mem_filter.mpr ⟨a.link.face,gp⟩
        have d := single_le_sum (fun Z _ => k (U ∈ groups S B Z)) y
        rw [ite_eq_left m] at d
        exact le_add_of_le_of_nonneg d f
      · have m : U ∈ partials S B H := mem_filter.mpr ⟨a.link.face,a,h⟩
        have d := single_le_sum (fun Z _ => k (U ∈ partials S B Z)) (mem_filter.mp a.hc).1
        rw [ite_eq_left m] at d
        exact le_add_of_nonneg_of_le e d
  · exact add_nonneg e f

lemma partial_bound (S : Finset α) (B : Finset (Finset α)) (H : Finset α) :
    ((partials S B H).card : ℤ) ≤
      5 * ∑ Y ∈ S.powersetCard 5, if H ∈ fours S B Y then (1:ℤ) else 0 := by
  by_cases ne : (partials S B H).Nonempty
  · obtain ⟨U,u⟩ := ne
    obtain ⟨_,a,nf⟩ := mem_filter.mp u
    obtain ⟨hh,_⟩ := mem_filter.mp a.hc
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
    have miss : ∃ Y ∈ H.powersetCard 5, degree B Y ≠ 6 := by
      by_contra m
      exact nf (fun Y y => Classical.byContradiction fun n => m ⟨Y,y,n⟩)
    obtain ⟨Y,y,b⟩ := miss
    obtain ⟨yh,yc⟩ := mem_powersetCard.mp y
    have ys : Y ∈ S.powersetCard 5 := mem_powersetCard.mpr ⟨yh.trans hs,yc⟩
    have f : H ∈ fours S B Y :=
      mem_filter.mpr ⟨hh,mem_filter.mpr ⟨hh,yh⟩,b,⟨U,a⟩⟩
    have bound : partials S B H ⊆ (H.powersetCard 5).erase Y := by
      intro V v
      obtain ⟨i,t,_⟩ := mem_filter.mp v
      exact mem_erase.mpr ⟨fun h => b (h ▸ t.six),mem_powersetCard.mpr
        ⟨(mem_filter.mp t.hc).2,(mem_powersetCard.mp i).2⟩⟩
    have k := card_le_card bound
    rw [card_erase_of_mem y,card_powersetCard,hc] at k
    have r : (6:ℕ).choose 5 = 6 := by decide
    rw [r] at k
    have j := single_le_sum
      (f := fun V => if H ∈ fours S B V then (1:ℤ) else 0)
      (fun _ _ => by split <;> decide) ys
    rw [ite_eq_left f] at j
    omega
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
  exact mul_nonneg (by decide) (sum_nonneg fun _ _ => by split <;> decide)

lemma ind_card {ι : Type*} [DecidableEq ι] {A D : Finset ι} (h : D ⊆ A) :
    (∑ X ∈ A, if X ∈ D then (1:ℤ) else 0) = (D.card : ℤ) := by
  have q : A.filter (· ∈ D) = D := by
    ext X
    exact mem_filter.trans ⟨fun t => t.2,fun t => ⟨h t,t⟩⟩
  rw [← sum_filter,q,sum_const,nsmul_eq_mul,mul_one]

theorem six_balance (S : Finset α) (B : Finset (Finset α)) :
    (∑ U ∈ S.powersetCard 5, owes S B U) ≤
      ∑ Y ∈ S.powersetCard 5, (((groups S B Y).card : ℤ) + 5*(fours S B Y).card) := by
  refine le_trans (sum_le_sum fun U _ => charge_full_or_partial S B U) ?_
  rw [sum_add_distrib,sum_comm,
    sum_comm (s := S.powersetCard 5) (t := S.powersetCard 6),sum_add_distrib]
  apply add_le_add
  · exact sum_le_sum fun _ _ => le_of_eq (ind_card (filter_subset _ _))
  refine le_trans (sum_le_sum fun H _ =>
    (ind_card (show partials S B H ⊆ S.powersetCard 5 from filter_subset _ _)).le.trans
      (partial_bound S B H)) ?_
  simp_rw [← mul_sum]
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => le_of_eq (ind_card (filter_subset _ _))) (by decide)


lemma Group.profile (L : Link S B Y) (ng : 0 < (groups S B Y).card) :
    5 ≤ ((extLevel S Y 6).filter (fun T => 3 ≤ w B T)).card := by
  obtain ⟨X,h⟩ := card_pos.mp ng
  obtain ⟨xS,a⟩ := mem_filter.mp h
  obtain ⟨xs,xc⟩ := mem_powersetCard.mp xS
  obtain ⟨ys,yc⟩ := mem_powersetCard.mp L.face
  have out : ∀ x ∈ X, x ∉ Y := fun x t => disjoint_left.mp a.shape.2.1 t
  rw [← xc]
  refine card_le_card_of_injOn (fun x => insert x Y) ?_ ?_
  · intro x hx
    have xy := out x hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset (xs hx) ys,by rw [card_insert_of_notMem xy,yc]⟩,subset_insert _ _⟩,?_⟩
    let R := (X.erase x).powersetCard 3
    have aux : ∀ M ∈ R, insert x M ∈ X.powersetCard 4 ∧ x ∉ M := by
      intro M hm
      obtain ⟨ms,mc⟩ := mem_powersetCard.mp hm
      have n : x ∉ M := fun q => notMem_erase x X (ms q)
      exact ⟨mem_powersetCard.mpr ⟨insert_subset hx (ms.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem n,mc]⟩,n⟩
    have count : R.card ≤ (through B (insert x Y)).card := by
      refine card_le_card_of_injOn (fun M => Y ∪ insert x M) ?_ ?_
      · intro M m
        exact mem_filter.mpr ⟨a.shape.2.2 _ (aux M m).1,
          insert_subset (mem_union_right _ (mem_insert_self _ _)) subset_union_left⟩
      intro M m N n e
      have p := Disjoint.mono_right (mem_powersetCard.mp (aux M m).1).1 a.shape.2.1.symm
      have q := Disjoint.mono_right (mem_powersetCard.mp (aux N n).1).1 a.shape.2.1.symm
      have j := congrArg (fun T => T \ Y) e
      change (Y ∪ insert x M) \ Y = (Y ∪ insert x N) \ Y at j
      rw [union_sdiff_cancel_left p,union_sdiff_cancel_left q] at j
      have l := congrArg (fun T : Finset α => T.erase x) j
      simpa only [erase_insert (aux M m).2,erase_insert (aux N n).2] using l
    have c : R.card = 4 := by
      unfold R
      rw [card_powersetCard,card_erase_of_mem hx,xc]
      decide
    change 3 ≤ w B (insert x Y)
    rw [w,← th_card]
    omega
  intro x hx z _ eq
  change insert x Y = insert z Y at eq
  have q : x ∈ insert z Y := eq ▸ mem_insert_self _ _
  exact (mem_insert.mp q).resolve_right (out x hx)


variable {D W : Finset α}

/-- A valid simple cover, independent of face. -/
structure Model (S : Finset α) (B : Finset (Finset α)) : Prop where
  ground : S.card = 25
  fit : B ⊆ S.powersetCard 9
  cover : ∀ T ∈ S.powersetCard 6, ∃ X ∈ B, T ⊆ X

omit [DecidableEq α] in
lemma Model.lk (m : Model S B) (h : Y ∈ S.powersetCard 5) : Link S B Y :=
  ⟨m.ground,m.fit,h,m.cover⟩

def hot (B : Finset (Finset α)) (H : Finset α) := H.filter (fun x => degree B (H.erase x) = 7)
def f (B : Finset (Finset α)) (H : Finset α) : ℤ := (hot B H).card
def q (B : Finset (Finset α)) (H : Finset α) : ℤ :=
  if f B H = 6 then 2 else if f B H = 5 then 1 else 0

lemma f_range (B : Finset (Finset α)) (h : H.card = 6) : 0 ≤ f B H ∧ f B H ≤ 6 := by
  have s : hot B H ⊆ H := filter_subset _ _
  have c := card_le_card s
  unfold f
  omega

lemma q_nonneg (B : Finset (Finset α)) (H : Finset α) : 0 ≤ q B H := by
  unfold q
  split <;> [decide;split <;> decide]

/-- High centers in any fixed seven-space have weight at most two. -/
lemma space_bound (m : Model S B) (wc : W.card = 7) (A : Finset (Finset α))
    (valid : ∀ H ∈ A, H ∈ S.powersetCard 6 ∧ H ⊆ W ∧ degree B H = 7 ∧ 5 ≤ f B H) :
    A.card ≤ 2 ∧ (∑ H ∈ A, q B H) ≤ 2 := by
  have reserve : ∀ H ∈ A, A.card + (hot B H).card ≤ 7 := by
    intro H h
    obtain ⟨hs,hw,dh,_⟩ := valid H h
    obtain ⟨s,c⟩ := mem_powersetCard.mp hs
    have miss : ∀ K ∈ A, ∃ x ∈ W \ hot B H, K = W.erase x := by
      intro K k
      obtain ⟨ks,kw,dk,_⟩ := valid K k
      have ck := (mem_powersetCard.mp ks).2
      obtain ⟨x,xw,xk⟩ := exists_mem_notMem_of_card_lt_card (show K.card < W.card by omega)
      have ek : K = W.erase x := eq_of_subset_of_card_le
        (fun z p => mem_erase.mpr ⟨fun e => xk (e ▸ p),kw p⟩)
        (by rw [card_erase_of_mem xw]; omega)
      refine ⟨x,mem_sdiff.mpr ⟨xw,?_⟩,ek⟩
      intro xh
      obtain ⟨r,t⟩ := mem_filter.mp xh
      have l := m.lk (show H.erase x ∈ S.powersetCard 5 from
        mem_powersetCard.mpr ⟨(erase_subset _ _).trans s,by rw [card_erase_of_mem r,c]⟩)
      have v : H.erase x ⊆ K := by
        rw [ek]
        exact erase_subset_erase _ hw
      have b := shared_face l (mem_filter.mpr ⟨hs,erase_subset _ _⟩)
        (mem_filter.mpr ⟨ks,v⟩) (fun e => xk (e ▸ r)) dh dk
      omega
    have bound : A.card ≤ (W \ hot B H).card := by
      apply card_le_card_of_surjOn W.erase
      intro K k
      obtain ⟨x,xw,ek⟩ := miss K k
      exact ⟨x,xw,ek.symm⟩
    have sub : hot B H ⊆ W := (filter_subset _ _).trans hw
    have j := card_sdiff_add_card_eq_card sub
    omega
  by_cases ne : A.Nonempty
  · obtain ⟨H,h⟩ := ne
    have b := reserve H h
    have d := (valid H h).2.2.2
    unfold f at d
    have c : A.card ≤ 2 := by omega
    refine ⟨c,?_⟩
    by_cases k : A.card = 2
    · have u : ∀ K ∈ A, q B K = 1 := by
        intro K hm
        have e := reserve K hm
        have p := (valid K hm).2.2.2
        unfold q f
        unfold f at p
        split <;> [omega;split <;> omega]
      rw [sum_congr rfl u,sum_const,nsmul_eq_mul,k]
      decide
    have p := sum_le_sum (s := A) (f := q B) (g := fun _ => (2:ℤ))
      (fun _ _ => by unfold q; split <;> [decide;split <;> decide])
    rw [sum_const,nsmul_eq_mul] at p
    omega
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,sum_empty]
  decide

/-- The weighted omitted-edge bound on any specified positions in an eight-set. -/
lemma graph_bound (m : Model S B) (dc : D.card = 8) (A : Finset (Finset α))
    (valid : ∀ H ∈ A, H ∈ S.powersetCard 6 ∧ H ⊆ D ∧ degree B H = 7 ∧
      5 ≤ f B H ∧ D \ H ⊆ X) :
    (∑ H ∈ A, q B H) ≤ X.card := by
  have s : (∑ H ∈ A, ∑ x ∈ X, if x ∈ D \ H then q B H else 0) ≤
      ∑ _x ∈ X, (2:ℤ) := by
    rw [sum_comm]
    apply sum_le_sum
    intro x _
    by_cases xd : x ∈ D
    · rw [← sum_filter]
      apply (space_bound (W := D.erase x) m (by rw [card_erase_of_mem xd,dc])
        _ ?_).2
      intro H h
      obtain ⟨a,t⟩ := mem_filter.mp h
      obtain ⟨hs,hd,c,d,_⟩ := valid H a
      exact ⟨hs,fun y p => mem_erase.mpr
        ⟨fun e => (mem_sdiff.mp t).2 (e ▸ p),hd p⟩,c,d⟩
    simp [xd]
  have t : ∀ H ∈ A, (∑ x ∈ X, if x ∈ D \ H then q B H else 0) = 2*q B H := by
    intro H h
    obtain ⟨hs,hd,_,_,j⟩ := valid H h
    have e : X.filter (· ∈ D \ H) = D \ H := by
      ext x
      exact mem_filter.trans ⟨fun r => r.2,fun r => ⟨j r,r⟩⟩
    rw [← sum_filter,e,sum_const,nsmul_eq_mul,card_sdiff_of_subset hd,dc,
      (mem_powersetCard.mp hs).2]
    rfl
  rw [sum_congr rfl t,← mul_sum,sum_const,nsmul_eq_mul] at s
  omega


def both (B : Finset (Finset α)) (D H K : Finset α) : Prop :=
  D \ K ⊆ hot B H ∧ D \ H ⊆ hot B K

def choices (B : Finset (Finset α)) (D H : Finset α) :=
  ((hot B H).powersetCard 2).image (fun P => D \ P)

noncomputable def missed (B A : Finset (Finset α)) (D H : Finset α) :=
  A.filter (fun K => both B D H K ∧ 5 ≤ f B H)

noncomputable def good (B A : Finset (Finset α)) (D H : Finset α) :=
  if 5 ≤ f B H then choices B D H \ missed B A D H else ∅

noncomputable def penalty (B : Finset (Finset α)) (D H K : Finset α) : ℤ :=
  if both B D H K ∧ 5 ≤ f B K then
    if f B H = 6 then (if f B K = 6 then 1 else 0) else q B K
  else 0

lemma penalties (m : Model S B) (dc : D.card = 8) (A : Finset (Finset α))
    (valid : ∀ K ∈ A, K ∈ S.powersetCard 6 ∧ K ⊆ D ∧ degree B K = 7)
    (H : Finset α) :
    let p := ∑ K ∈ A, penalty B D H K
    p ≤ f B H ∧ (f B H = 6 → p ≤ 3) := by
  let R := A.filter (fun K => both B D H K ∧ 5 ≤ f B K)
  have t : (∑ K ∈ R, q B K) ≤ f B H := by
    apply graph_bound m dc
    intro K k
    obtain ⟨a,b,c⟩ := mem_filter.mp k
    obtain ⟨s,d,e⟩ := valid K a
    exact ⟨s,d,e,c,b.1⟩
  dsimp only
  unfold penalty
  rw [← sum_filter]
  change (∑ K ∈ R, if f B H = 6 then (if f B K = 6 then 1 else 0) else q B K) ≤ _ ∧ (f B H = 6 → (∑ K ∈ R, if f B H = 6 then (if f B K = 6 then 1 else 0) else q B K) ≤ 3)
  by_cases j : f B H = 6
  · simp only [j,ite_true] at t ⊢
    have p : 2*(∑ K ∈ R, if f B K = 6 then (1:ℤ) else 0) ≤ ∑ K ∈ R, q B K := by
      rw [mul_sum]
      apply sum_le_sum
      intro K _
      unfold q
      split <;> [decide;split <;> decide]
    omega
  simpa only [j,ite_false,false_implies,and_true] using t

lemma misses (B A : Finset (Finset α)) (D : Finset α)
    (valid : ∀ K ∈ A, K ∈ S.powersetCard 6 ∧ K ⊆ D ∧ degree B K = 7) :
    (∑ H ∈ A, ((missed B A D H).card : ℤ)) ≤
    ∑ H ∈ A, ∑ K ∈ A, penalty B D H K := by
  let r := fun H K => if both B D H K ∧ 5 ≤ f B H then (1:ℤ) else 0
  have symm : ∀ H ∈ A, ∀ K ∈ A,
      r H K + r K H ≤ penalty B D H K + penalty B D K H := by
    intro H h K k
    have e : both B D K H ↔ both B D H K := and_comm
    have x := f_range B (mem_powersetCard.mp (valid H h).1).2
    have y := f_range B (mem_powersetCard.mp (valid K k).1).2
    unfold r penalty q
    simp only [e]
    by_cases b : both B D H K
    · simp only [b,true_and]
      by_cases h6 : f B H = 6 <;> by_cases k6 : f B K = 6 <;>
        by_cases h5 : f B H = 5 <;> by_cases k5 : f B K = 5 <;>
        simp only [h6,k6,h5,k5,ite_true,ite_false] <;> omega
    simp [b]
  have b := sum_le_sum fun H h => sum_le_sum (symm H h)
  simp_rw [sum_add_distrib] at b
  have c : (∑ H ∈ A, ∑ K ∈ A, r K H) = ∑ H ∈ A, ∑ K ∈ A, r H K := sum_comm
  have d : (∑ H ∈ A, ∑ K ∈ A, penalty B D K H) =
      ∑ H ∈ A, ∑ K ∈ A, penalty B D H K := sum_comm
  rw [c,d] at b
  have eq : ∀ H ∈ A, ((missed B A D H).card : ℤ) = ∑ K ∈ A, r H K := by
    intro H _
    unfold r missed
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_congr rfl eq]
  omega

lemma choices_card (B : Finset (Finset α)) (hd : H ⊆ D) :
    (choices B D H).card = (hot B H).card.choose 2 := by
  unfold choices
  rw [card_image_of_injOn,card_powersetCard]
  intro P p Q q eq
  have pd : P ⊆ D := ((mem_powersetCard.mp p).1.trans (filter_subset _ _)).trans hd
  have qd : Q ⊆ D := ((mem_powersetCard.mp q).1.trans (filter_subset _ _)).trans hd
  exact (Finset.sdiff_sdiff_eq_self pd).symm.trans
    ((congrArg (fun Z => D \ Z) eq).trans (Finset.sdiff_sdiff_eq_self qd))

theorem paired_balance (m : Model S B) (dc : D.card = 8) (A : Finset (Finset α))
    (valid : ∀ K ∈ A, K ∈ S.powersetCard 6 ∧ K ⊆ D ∧ degree B K = 7) :
    (∑ H ∈ A, 2*f B H) ≤ ∑ H ∈ A, (6*(6-f B H) + (good B A D H).card) := by
  have pt : ∀ H ∈ A, 2*f B H + (∑ K ∈ A, penalty B D H K) ≤
      6*(6-f B H) + (good B A D H).card + (missed B A D H).card := by
    intro H h
    obtain ⟨hs,hd,_⟩ := valid H h
    have r := f_range B (mem_powersetCard.mp hs).2
    obtain ⟨b,c⟩ := penalties m dc A valid H
    by_cases high : 5 ≤ f B H
    · have t := card_le_card_sdiff_add_card (s := choices B D H) (t := missed B A D H)
      rw [choices_card B hd] at t
      rw [good,ite_eq_left high]
      by_cases full : f B H = 6
      · have z : (hot B H).card = 6 := by unfold f at full; omega
        rw [z,show (6:ℕ).choose 2 = 15 by decide] at t
        omega
      have z : (hot B H).card = 5 := by unfold f at high full r; omega
      rw [z,show (5:ℕ).choose 2 = 10 by decide] at t
      omega
    omega
  have t := sum_le_sum pt
  rw [sum_add_distrib,sum_add_distrib] at t
  have d := misses B A D valid
  omega


/-- Seven-member exception at U anchored at H. -/
structure Seven (S : Finset α) (B : Finset (Finset α)) (U H : Finset α) : Prop where
  link : Link S B U
  hc : H ∈ extLevel S U 6
  cen : degree B H = 7
  sev : degree B U = 7

lemma Seven.unique (a : Seven S B U H) (b : Seven S B U K) : H = K :=
  unique_center a.link a.hc b.hc (by rw [g,w,a.sev,a.cen]; decide)
    (by rw [g,w,a.sev,b.cen]; decide)

lemma Seven.fiber (a : Seven S B U H) : through B U = through B H := by
  have c := th_card B U
  have d := th_card B H
  rw [a.sev] at c
  rw [a.cen] at d
  exact (eq_of_subset_of_card_le (th_mono _ (mem_filter.mp a.hc).2) (by omega)).symm

lemma Seven.force (a : Seven S B U H) (x : X ∈ B) (j : U ⊆ X) : H ⊆ X := by
  have r : X ∈ through B U := mem_filter.mpr ⟨x,j⟩
  rw [a.fiber] at r
  exact (mem_filter.mp r).2

lemma Seven.restrict (a : Seven S B U H) (Z : Finset α) :
    through B (U ∪ Z) = through B (H ∪ Z) := by
  ext T
  simp only [through,mem_filter,union_subset_iff]
  exact ⟨fun e => ⟨e.1,a.force e.1 e.2.1,e.2.2⟩,fun e =>
    ⟨e.1,(mem_filter.mp a.hc).2.trans e.2.1,e.2.2⟩⟩

lemma Seven.w_eq (a : Seven S B U H) (z : α) :
    w B (insert z U) = w B (insert z H) := by
  have e := a.restrict {z}
  rw [union_comm U,union_comm H,singleton_union,singleton_union] at e
  rw [w,w,← th_card,← th_card,e]

lemma Seven.index (a : Seven S B U H) :
    (extLevel S U 6).erase H = (S \ H).image (fun z => insert z U) := by
  have hu := (mem_powersetCard.mp a.link.face).2
  obtain ⟨hh,uh⟩ := mem_filter.mp a.hc
  have hc := (mem_powersetCard.mp hh).2
  ext T
  constructor
  · intro t
    obtain ⟨n,v⟩ := mem_erase.mp t
    obtain ⟨s,r⟩ := mem_filter.mp v
    obtain ⟨ts,tc⟩ := mem_powersetCard.mp s
    obtain ⟨z,zt,_,eq⟩ := insert_gap hu tc r
    refine mem_image.mpr ⟨z,mem_sdiff.mpr ⟨ts zt,?_⟩,eq.symm⟩
    intro zh
    exact n (eq_of_subset_of_card_le (by rw [eq]; exact insert_subset zh uh) (by omega))
  intro t
  obtain ⟨z,k,rfl⟩ := mem_image.mp t
  obtain ⟨zs,zh⟩ := mem_sdiff.mp k
  exact mem_erase.mpr ⟨fun eq => zh (eq ▸ mem_insert_self z U),
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset zs (mem_powersetCard.mp a.link.face).1,
      by rw [card_insert_of_notMem (show z ∉ U from fun v => zh (uh v)),hu]⟩,subset_insert _ _⟩⟩

lemma Seven.sum (a : Seven S B U H) : (∑ z ∈ S \ H, w B (insert z H)) = 2 := by
  have e := sum_erase_add _ (w B) a.hc
  have inj : Set.InjOn (fun z => insert z U) ↑(S \ H) := by
    intro x hx y _ eq
    change insert x U = insert y U at eq
    exact (mem_insert.mp (eq ▸ mem_insert_self x U : x ∈ insert y U)).resolve_right
      (fun z => (mem_sdiff.mp hx).2 ((mem_filter.mp a.hc).2 z))
  rw [a.index,sum_image inj,sum_w a.link,g,a.sev] at e
  simp_rw [a.w_eq] at e
  have h : w B H = 6 := by rw [w,a.cen]; decide
  omega

lemma Seven.nonneg (a : Seven S B U H) {z : α} (zS : z ∈ S \ H) :
    0 ≤ w B (insert z H) := by
  rw [← a.w_eq]
  have v : insert z U ∈ (extLevel S U 6).erase H :=
    a.index.symm ▸ mem_image.mpr ⟨z,zS,rfl⟩
  exact w_nonneg a.link (mem_filter.mp (mem_erase.mp v).2).1

def reps (S : Finset α) (B : Finset (Finset α)) (H : Finset α) :=
  (S \ H).filter (fun z => 1 ≤ w B (insert z H))

lemma Seven.reps_sum (a : Seven S B U H) : (∑ z ∈ reps S B H, w B (insert z H)) = 2 := by
  rw [← a.sum]
  apply sum_subset (filter_subset _ _)
  intro z zs n
  have t := a.nonneg zs
  have k : ¬ 1 ≤ w B (insert z H) := fun r => n (mem_filter.mpr ⟨zs,r⟩)
  omega

lemma Seven.classify (a : Seven S B U H) :
    ((reps S B H).card = 1 ∧ ∀ z ∈ reps S B H, degree B (insert z H) = 3) ∨
    ((reps S B H).card = 2 ∧ ∀ z ∈ reps S B H, degree B (insert z H) = 2) := by
  have e := a.reps_sum
  have t := sum_le_sum (s := reps S B H) (f := fun _ => (1:ℤ))
    (g := fun z => w B (insert z H)) (fun _ h => (mem_filter.mp h).2)
  rw [sum_const,nsmul_eq_mul,mul_one] at t
  by_cases c : (reps S B H).card = 1
  · refine .inl ⟨c,?_⟩
    obtain ⟨r,h⟩ := card_eq_one.mp c
    rw [h,sum_singleton,w] at e
    rw [h]
    intro z m
    rw [mem_singleton.mp m]
    omega
  have ne : (reps S B H).Nonempty := by
    by_contra n
    rw [not_nonempty_iff_eq_empty.mp n,sum_empty] at e
    contradiction
  have p := card_pos.mpr ne
  have k : (reps S B H).card = 2 := by omega
  refine .inr ⟨k,?_⟩
  intro z v
  have q := sum_erase_add _ (fun x => w B (insert x H)) v
  have r := sum_le_sum (s := (reps S B H).erase z) (f := fun _ => (1:ℤ))
    (g := fun x => w B (insert x H)) (fun _ h => (mem_filter.mp (mem_erase.mp h).2).2)
  rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem v,k] at r
  have d : 1 ≤ w B (insert z H) := (mem_filter.mp v).2
  rw [e,w] at q
  rw [w] at d
  omega


lemma dmono (B : Finset (Finset α)) (p : U ⊆ V) : degree B V ≤ degree B U := by
  rw [← th_card,← th_card]
  exact Int.ofNat_le.mpr (card_le_card (th_mono _ p))

lemma two_le {T : Finset α} (x : X ∈ B) (y : Y ∈ B) (ne : X ≠ Y)
    (p : T ⊆ X ∩ Y) : 2 ≤ degree B T := by
  have sub : ({X,Y} : Finset (Finset α)) ⊆ through B T := by
    intro Z z
    rcases mem_insert.mp z with r|r
    · subst Z; exact mem_filter.mpr ⟨x,p.trans inter_subset_left⟩
    rw [mem_singleton.mp r]
    exact mem_filter.mpr ⟨y,p.trans inter_subset_right⟩
  have e := card_le_card sub
  rw [card_insert_of_notMem (show X ∉ ({Y} : Finset (Finset α)) by simpa using ne),card_singleton] at e
  rw [← th_card]
  omega

structure Hard (S : Finset α) (B : Finset (Finset α)) (D : Finset α) : Prop where
  inside : D ⊆ S
  shape : (D.card = 7 ∧ (degree B D = 3 ∨ degree B D = 2)) ∨
    (D.card = 8 ∧ degree B D = 2)
  meet : ∀ X ∈ through B D, ∀ Y ∈ through B D, X ≠ Y → X ∩ Y = D

def tower (S : Finset α) (B : Finset (Finset α)) (H : Finset α) := H ∪ reps S B H

lemma Seven.lift (_a : Seven S B U H) (sub : H ⊆ D) (ds : D ⊆ S) (j : 2 ≤ degree B D) :
    D ⊆ tower S B H := by
  intro z zd
  by_cases zh : z ∈ H
  · exact mem_union_left _ zh
  have t := dmono B (insert_subset zd sub)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ds zd,zh⟩,by rw [w]; omega⟩)

lemma Seven.tower_card (a : Seven S B U H) :
    (tower S B H).card = 6 + (reps S B H).card ∧ tower S B H ⊆ S := by
  obtain ⟨hs,c⟩ := mem_powersetCard.mp (mem_filter.mp a.hc).1
  have d : Disjoint H (reps S B H) := disjoint_left.mpr
    fun _ h t => (mem_sdiff.mp (mem_filter.mp t).1).2 h
  exact ⟨by rw [tower,card_union_of_disjoint d,c],
    union_subset hs (fun _ r => (mem_sdiff.mp (mem_filter.mp r).1).1)⟩

lemma Seven.eight (a : Seven S B U H) (d : D ∈ extLevel S H 8) (j : 2 ≤ degree B D) :
    D = tower S B H ∧ (reps S B H).card = 2 ∧ degree B D = 2 := by
  obtain ⟨t,p⟩ := mem_filter.mp d
  obtain ⟨ds,dc⟩ := mem_powersetCard.mp t
  have l := a.lift p ds j
  have b := card_le_card l
  rw [a.tower_card.1] at b
  rcases a.classify with ⟨e,_⟩|⟨e,k⟩
  · omega
  have i := eq_of_subset_of_card_le l (by rw [a.tower_card.1]; omega)
  obtain ⟨z,v⟩ := card_pos.mp (show 0 < (reps S B H).card by omega)
  have zd : z ∈ D := i.symm ▸ mem_union_right H v
  have u := dmono B (insert_subset zd p)
  rw [k z v] at u
  exact ⟨i,e,by omega⟩

def paired (S : Finset α) (B : Finset (Finset α)) (H : Finset α) : Prop :=
  ∃ D ∈ extLevel S H 8, degree B D = 2

lemma Seven.blocks_meet (a : Seven S B U H)
    (x : X ∈ through B H) (y : Y ∈ through B H) (ne : X ≠ Y) :
    X ∩ Y ⊆ tower S B H := by
  obtain ⟨bx,px⟩ := mem_filter.mp x
  obtain ⟨by',py⟩ := mem_filter.mp y
  exact a.lift (subset_inter px py)
    (inter_subset_left.trans (mem_powersetCard.mp (a.link.fit bx)).1)
    (two_le bx by' ne (Subset.refl _))

lemma Seven.hard8 (a : Seven S B U H) (d : D ∈ extLevel S H 8) (j : degree B D = 2) :
    Hard S B D := by
  obtain ⟨t,p⟩ := mem_filter.mp d
  obtain ⟨ds,dc⟩ := mem_powersetCard.mp t
  refine ⟨ds,.inr ⟨dc,j⟩,?_⟩
  intro X x Y y ne
  have u := a.blocks_meet (th_mono B p x) (th_mono B p y) ne
  rw [← (a.eight d j.ge).1] at u
  exact Subset.antisymm u (subset_inter (mem_filter.mp x).2 (mem_filter.mp y).2)

lemma Seven.hard7 (a : Seven S B U H) (plain : ¬ paired S B H)
    {z : α} (v : z ∈ reps S B H) : Hard S B (insert z H) := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp a.hc).1
  obtain ⟨zs,zh⟩ := mem_sdiff.mp (mem_filter.mp v).1
  have dc : (insert z H).card = 7 := by rw [card_insert_of_notMem zh,hc]
  refine ⟨insert_subset zs hs,.inl ⟨dc,?_⟩,?_⟩
  · rcases a.classify with ⟨_,k⟩|⟨_,k⟩
    · exact Or.inl (k z v)
    exact Or.inr (k z v)
  intro X x Y y ne
  have l := subset_inter (mem_filter.mp x).2 (mem_filter.mp y).2
  have gap : (X ∩ Y).card < 9 := by
    have r := (mem_powersetCard.mp (a.link.fit (mem_filter.mp x).1)).2
    have s := (mem_powersetCard.mp (a.link.fit (mem_filter.mp y).1)).2
    by_contra t
    have t1 : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
    have t2 : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ne (t1.symm.trans t2)
  symm
  apply eq_of_subset_of_card_le l
  by_contra n
  have m : X ∩ Y ∈ extLevel S H 8 := mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨inter_subset_left.trans (mem_powersetCard.mp (a.link.fit (mem_filter.mp x).1)).1,by omega⟩,
    (subset_insert _ _).trans l⟩
  exact plain ⟨_,m,(a.eight m (two_le (mem_filter.mp x).1 (mem_filter.mp y).1 ne
    (Subset.refl _))).2.2⟩

noncomputable def rate (S : Finset α) (B : Finset (Finset α)) (H : Finset α) : ℤ :=
  if (reps S B H).card = 1 then 545768 else 469200

lemma Seven.cost (a : Seven S B U H) : 0 ≤ scaledCost S B U + rate S B H := by
  rcases seven_special a.link (by rw [g,a.sev]; decide) a.hc (by rw [w,a.cen]; decide)
    with ⟨⟨V,v,e⟩,_,p⟩|⟨_,p⟩
  · rw [a.index] at v
    obtain ⟨z,vz,rfl⟩ := mem_image.mp v
    rw [a.w_eq] at e
    have r : z ∈ reps S B H := mem_filter.mpr ⟨vz,by omega⟩
    rcases a.classify with ⟨h,_⟩|⟨_,j⟩
    · rw [rate,ite_eq_left h]; omega
    rw [w,j z r] at e
    omega
  unfold rate
  split <;> omega


def ordinary (S : Finset α) (B : Finset (Finset α)) (Y : Finset α) : Prop :=
  (¬ ∃ H, Six S B Y H) ∧ (¬ ∃ H, Seven S B Y H)

def pool (B : Finset (Finset α)) (D Y : Finset α) :=
  (D \ Y).filter (fun x => through B (insert x Y) = through B D)

lemma Hard.two (a : Hard S B D) : 2 ≤ degree B D ∧ degree B D ≤ 3 := by
  rcases a.shape with ⟨_,j⟩|⟨_,j⟩ <;> omega

lemma Hard.cover (a : Hard S B D) (sub : through B D ⊆ through B H) : H ⊆ D := by
  have p := a.two.1
  rw [← th_card] at p
  obtain ⟨X,x,Y,y,n⟩ := one_lt_card.mp (show 1 < (through B D).card by omega)
  rw [← a.meet X x Y y n]
  exact subset_inter (mem_filter.mp (sub x)).2 (mem_filter.mp (sub y)).2

lemma Hard.single (a : Hard S B D) (b : Hard S B W)
    (e : through B D = through B W) : D = W :=
  Subset.antisymm (b.cover e.ge) (a.cover e.le)

lemma Seven.hot_face (a : Seven S B U H) {x : α} (hx : x ∈ hot B H) :
    Seven S B (H.erase x) H := by
  obtain ⟨h,j⟩ := mem_filter.mp hx
  have t := (mem_filter.mp a.hc).1
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp t
  exact ⟨⟨a.link.ground,a.link.fit,mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
    by rw [card_erase_of_mem h,hc]⟩,a.link.cover⟩,
    mem_filter.mpr ⟨t,erase_subset _ _⟩,a.cen,j⟩

lemma Seven.pair_pool (a : Seven S B U H) (e : H ∪ Y = D)
    (p : H \ Y ∈ (hot B H).powersetCard 2) : H \ Y ⊆ pool B D Y := by
  intro x hx
  obtain ⟨ss,c⟩ := mem_powersetCard.mp p
  obtain ⟨h,ny⟩ := mem_sdiff.mp hx
  have xd : x ∈ D := e ▸ mem_union_left _ h
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨xd,ny⟩,?_⟩
  have yd : Y ⊆ D := e ▸ subset_union_right
  apply Subset.antisymm _ (th_mono _ (insert_subset xd yd))
  intro T t
  obtain ⟨b,r⟩ := mem_filter.mp t
  obtain ⟨xt,yt⟩ := insert_subset_iff.mp r
  have z : ((H \ Y).erase x).card = 1 := by rw [card_erase_of_mem hx,c]
  obtain ⟨w,wq⟩ := card_eq_one.mp z
  have wh : w ∈ H \ Y := (mem_erase.mp (wq.symm ▸ mem_singleton_self w :
    w ∈ (H \ Y).erase x)).2
  have u : H.erase w ⊆ T := by
    intro k km
    obtain ⟨n,kh⟩ := mem_erase.mp km
    by_cases ky : k ∈ Y
    · exact yt ky
    by_cases eq : k = x
    · exact eq.symm ▸ xt
    have zz := mem_erase.mpr ⟨eq,mem_sdiff.mpr ⟨kh,ky⟩⟩
    rw [wq,mem_singleton] at zz
    exact (n zz).elim
  exact mem_filter.mpr ⟨b,e ▸ union_subset ((a.hot_face (ss wh)).force b u) yt⟩

lemma Hard.alt (a : Hard S B D) (l : Link S B Y) (ys : Y ⊆ D)
    (p : H \ Y ∈ (hot B H).powersetCard 2) (r : H \ Y ⊆ pool B D Y)
    (bad : ¬ ordinary S B Y) :
    D.card = 8 ∧ Seven S B Y (D \ (H \ Y)) := by
  have c := a.two
  have uc := (mem_powersetCard.mp l.face).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (H \ Y).card by rw [(mem_powersetCard.mp p).2]; decide)
  obtain ⟨v,eq⟩ := mem_filter.mp (r hx)
  obtain ⟨xd,xy⟩ := mem_sdiff.mp v
  have m : insert x Y ∈ extLevel S Y 6 := mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨insert_subset (a.inside xd) (ys.trans a.inside),by rw [card_insert_of_notMem xy,uc]⟩,
    subset_insert _ _⟩
  have d : degree B (insert x Y) = degree B D := by rw [← th_card,← th_card,eq]
  have no : ¬ ∃ C, Six S B Y C := by
    rintro ⟨C,u⟩
    have n : insert x Y ≠ C := fun e => by rw [e,u.five] at d; omega
    have z := erase_le l u.hc (mem_erase.mpr ⟨n,m⟩)
    rw [w,w,g,u.five,u.six,d] at z
    omega
  obtain ⟨K,b⟩ := Classical.byContradiction
    (show (¬ ∃ C, Seven S B Y C) → False from fun n => bad ⟨no,n⟩)
  have kd := a.cover (H := K) (by rw [← b.fiber]; exact th_mono _ ys)
  have kc := (mem_powersetCard.mp (mem_filter.mp b.hc).1).2
  have kq : K ⊆ D \ (H \ Y) := by
    intro z zk
    refine mem_sdiff.mpr ⟨kd zk,?_⟩
    intro h
    have e := (mem_filter.mp (r h)).2
    have t := dmono B (insert_subset zk (mem_filter.mp b.hc).2)
    rw [b.cen,← th_card,e,th_card] at t
    omega
  have sub : H \ Y ⊆ D := r.trans ((filter_subset _ _).trans sdiff_subset)
  have k := card_le_card kq
  rw [card_sdiff_of_subset sub,(mem_powersetCard.mp p).2,kc] at k
  have dc : D.card = 8 := by rcases a.shape with ⟨z,_⟩|⟨z,_⟩ <;> omega
  have e := eq_of_subset_of_card_le kq (by
    rw [card_sdiff_of_subset sub,(mem_powersetCard.mp p).2,kc,dc])
  exact ⟨dc,e ▸ b⟩


noncomputable def anchors (S : Finset α) (B : Finset (Finset α)) :=
  (S.powersetCard 6).filter (fun H => ∃ U, Seven S B U H)

noncomputable def slots (S : Finset α) (B : Finset (Finset α)) (D : Finset α) :=
  (anchors S B).filter (fun H => H ⊆ D ∧ (D.card = 8 ∨ ¬ paired S B H))

noncomputable def frames (S : Finset α) (B : Finset (Finset α)) :=
  S.powerset.filter (Hard S B)

lemma valid_slot (v : H ∈ slots S B D) :
    H ∈ S.powersetCard 6 ∧ H ⊆ D ∧ degree B H = 7 := by
  obtain ⟨a,p,_⟩ := mem_filter.mp v
  obtain ⟨s,U,u⟩ := mem_filter.mp a
  exact ⟨s,p,u.cen⟩

lemma slot_src (v : H ∈ slots S B D) : ∃ U, Seven S B U H :=
  (mem_filter.mp (mem_filter.mp v).1).2

structure Offer (S : Finset α) (B : Finset (Finset α)) (D H Y : Finset α) : Prop where
  ys : Y ⊆ D
  pos : H \ Y ∈ (hot B H).powersetCard 2
  twins : H \ Y ⊆ pool B D Y
  high : D.card = 8 → 5 ≤ f B H
  ord : ordinary S B Y

/-- In fifths of a scaledCost unit. -/
def price (B : Finset (Finset α)) (D H Y : Finset α) : ℤ :=
  if D.card = 7 then (if degree B D = 3 then 1091536 else 469200)
  else if degree B (D \ (H \ Y)) = 7 then 1173000 else 586500

noncomputable def ticket (S : Finset α) (B : Finset (Finset α)) (D H Y : Finset α) : ℤ :=
  if Offer S B D H Y then price B D H Y else 0

noncomputable def revenue (S : Finset α) (B : Finset (Finset α)) (D H : Finset α) : ℤ :=
  ∑ Y ∈ S.powersetCard 5, ticket S B D H Y

lemma ticket_nonneg (S : Finset α) (B : Finset (Finset α)) (D H Y : Finset α) :
    0 ≤ ticket S B D H Y := by
  unfold ticket price
  split <;> [split <;> split <;> decide;decide]

lemma pool_through (a : Seven S B U H) (s : H ⊆ D)
    (d : Hard S B D) (r : Y ⊆ D) (l : Link S B Y)
    (p : H \ Y ∈ (hot B H).powersetCard 2) : H \ Y ⊆ pool B D Y := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp a.hc).1
  have k := card_sdiff_add_card H Y
  rw [(mem_powersetCard.mp p).2,(mem_powersetCard.mp l.face).2] at k
  have sub : H ∪ Y ⊆ D := union_subset s r
  have cut : through B (H ∪ Y) = through B D := by
    rcases d.shape with ⟨dc,_⟩|⟨dc,j⟩
    · rw [eq_of_subset_of_card_le sub (by omega)]
    have m : D ∈ extLevel S H 8 := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨d.inside,dc⟩,s⟩
    obtain ⟨t,c,_⟩ := a.eight m j.ge
    obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card (show H.card < (H ∪ Y).card by omega)
    have zr : z ∈ reps S B H :=
      (mem_union.mp (t ▸ sub hz : z ∈ tower S B H)).resolve_left nz
    have deg : degree B (insert z H) = 2 := by
      rcases a.classify with ⟨x,_⟩|⟨_,x⟩
      · omega
      exact x z zr
    have b := dmono B (insert_subset hz (show H ⊆ H ∪ Y from subset_union_left))
    rw [deg,← j,← th_card,← th_card] at b
    exact (eq_of_subset_of_card_le (th_mono B sub) (Int.ofNat_le.mp b)).symm
  intro x hx
  obtain ⟨v,e⟩ := mem_filter.mp (a.pair_pool rfl p hx)
  rw [cut] at e
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub (mem_sdiff.mp v).1,(mem_sdiff.mp v).2⟩,e⟩


def fiber (S D H K : Finset α) := (S.powersetCard 5).filter (fun Y => D \ (H \ Y) = K)

lemma revenue_bound (S : Finset α) (B : Finset (Finset α)) (D H : Finset α)
    (A : Finset (Finset α)) (v : ℤ)
    (p : ∀ K ∈ A, v ≤ ∑ Y ∈ fiber S D H K, ticket S B D H Y) :
    A.card * v ≤ revenue S B D H := by
  have b := sum_le_sum p
  rw [sum_const,nsmul_eq_mul] at b
  refine b.trans ?_
  unfold fiber
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun Y _ _ => ticket_nonneg _ _ _ _ _)

lemma cut_shape (B : Finset (Finset α)) (hd : H ⊆ D) (k : K ∈ choices B D H) :
    K ⊆ D ∧ (D \ H) ⊆ K ∧ K.card = D.card - 2 ∧
    H \ K ∈ (hot B H).powersetCard 2 ∧ D \ (H \ K) = K := by
  obtain ⟨P,p,rfl⟩ := mem_image.mp k
  obtain ⟨sub,c⟩ := mem_powersetCard.mp p
  have ph : P ⊆ H := sub.trans (filter_subset _ _)
  have e : H \ (D \ P) = P := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun t => Classical.byContradiction fun n => t.2 ⟨hd t.1,n⟩,
      fun t => ⟨ph t,fun v => v.2 t⟩⟩
  rw [e,card_sdiff_of_subset (ph.trans hd),c]
  exact ⟨sdiff_subset,sdiff_subset_sdiff (Subset.refl _) ph,rfl,p,rfl⟩

def flatPrice (B : Finset (Finset α)) (D : Finset α) : ℤ :=
  if degree B D = 3 then 1091536 else 469200

lemma plain_lower (m : Model S B) (d : Hard S B D) (dc : D.card = 7)
    (s : H ∈ slots S B D) :
    (hot B H).card.choose 2 * flatPrice B D ≤ revenue S B D H := by
  obtain ⟨_,hd,_⟩ := valid_slot s
  obtain ⟨U,a⟩ := slot_src s
  rw [← choices_card B hd]
  apply revenue_bound
  intro K k
  obtain ⟨kd,_,kc,p,e⟩ := cut_shape B hd k
  have ks : K ∈ S.powersetCard 5 := mem_powersetCard.mpr ⟨kd.trans d.inside,by omega⟩
  have l := m.lk ks
  have t := pool_through a hd d kd l p
  have ord : ordinary S B K := Classical.byContradiction fun n => by
    have q := (d.alt l kd p t n).1
    omega
  have o : Offer S B D H K := ⟨kd,p,t,by omega,ord⟩
  have j : K ∈ fiber S D H K := mem_filter.mpr ⟨ks,e⟩
  refine le_trans ?_ (single_le_sum (fun Y _ => ticket_nonneg S B D H Y) j)
  rw [ticket,ite_eq_left o,price,ite_eq_left dc,flatPrice]

lemma paired_fiber (m : Model S B) (d : Hard S B D) (dc : D.card = 8)
    (s : H ∈ slots S B D) (k : K ∈ good B (slots S B D) D H) :
    1173000 ≤ ∑ Y ∈ fiber S D H K, ticket S B D H Y := by
  obtain ⟨hs,hd,_⟩ := valid_slot s
  obtain ⟨U,a⟩ := slot_src s
  have high : 5 ≤ f B H := by
    by_contra n
    simp [good,n] at k
  rw [good,ite_eq_left high] at k
  obtain ⟨pos,notm⟩ := mem_sdiff.mp k
  obtain ⟨kd,ik,kc,p,e⟩ := cut_shape B hd pos
  rw [dc] at kc
  have cnt : (D \ H).card = 2 := by
    rw [card_sdiff_of_subset hd,dc,(mem_powersetCard.mp hs).2]
  have info : ∀ x ∈ D \ H, K.erase x ∈ fiber S D H K ∧
      ((ordinary S B (K.erase x) ∧ ticket S B D H (K.erase x) =
        (if degree B K = 7 then 1173000 else 586500)) ∨
       (Seven S B (K.erase x) K ∧ x ∈ hot B K)) := by
    intro x xh
    have xk := ik xh
    have ys : K.erase x ∈ S.powersetCard 5 :=
      mem_powersetCard.mpr ⟨(erase_subset _ _).trans (kd.trans d.inside),
        by rw [card_erase_of_mem xk,kc]⟩
    have yz : H \ K.erase x = H \ K := by
      ext z
      simp only [mem_sdiff,mem_erase]
      exact ⟨fun h => ⟨h.1,fun g => h.2 ⟨fun t => (mem_sdiff.mp xh).2 (t ▸ h.1),g⟩⟩,
        fun h => ⟨h.1,fun g => h.2 g.2⟩⟩
    have cur : D \ (H \ K.erase x) = K := yz.symm ▸ e
    have yd := (erase_subset x K).trans kd
    have pr : H \ K.erase x ∈ (hot B H).powersetCard 2 := yz.symm ▸ p
    have r := pool_through a hd d yd (m.lk ys) pr
    refine ⟨mem_filter.mpr ⟨ys,cur⟩,?_⟩
    by_cases ord : ordinary S B (K.erase x)
    · have o : Offer S B D H (K.erase x) := ⟨yd,pr,r,fun _ => high,ord⟩
      exact Or.inl ⟨ord,by rw [ticket,ite_eq_left o,price,cur,dc]; simp⟩
    have q := (d.alt (m.lk ys) yd pr r ord).2
    rw [cur] at q
    exact Or.inr ⟨q,mem_filter.mpr ⟨xk,q.sev⟩⟩
  by_cases full : degree B K = 7
  · have any : ∃ x ∈ D \ H, ticket S B D H (K.erase x) = 1173000 := by
      by_contra n
      have all : ∀ x ∈ D \ H, Seven S B (K.erase x) K ∧ x ∈ hot B K := by
        intro x hx
        rcases (info x hx).2 with ⟨_,t⟩|q
        · rw [ite_eq_left full] at t
          exact (n ⟨x,hx,t⟩).elim
        exact q
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (D \ H).card by omega)
      have ks : K ∈ slots S B D := mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_filter.mp (all x hx).1.hc).1,_,(all x hx).1⟩,kd,Or.inl dc⟩
      have cut : D \ K = H \ K := by
        exact (congrArg (fun Z => D \ Z) e.symm).trans
          (Finset.sdiff_sdiff_eq_self (sdiff_subset.trans hd))
      have v : D \ K ⊆ hot B H := cut.symm ▸ (mem_powersetCard.mp p).1
      exact notm (mem_filter.mpr ⟨ks,⟨v,fun z h => (all z h).2⟩,high⟩)
    obtain ⟨x,hx,eq⟩ := any
    exact eq.ge.trans (single_le_sum (fun Y _ => ticket_nonneg S B D H Y) (info x hx).1)
  have sub : (D \ H).image K.erase ⊆ fiber S D H K := by
    intro Y y
    obtain ⟨x,hx,rfl⟩ := mem_image.mp y
    exact (info x hx).1
  have val : ∀ x ∈ D \ H, ticket S B D H (K.erase x) = 586500 := by
    intro x hx
    rcases (info x hx).2 with ⟨_,t⟩|⟨q,_⟩
    · simpa [full] using t
    exact (full q.cen).elim
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (f := ticket S B D H) (fun _ _ _ => ticket_nonneg _ _ _ _ _))
  have inj : Set.InjOn K.erase ↑(D \ H) :=
    fun _ x _ y eq => (erase_inj K (ik x)).mp eq
  rw [sum_image inj,sum_congr rfl val,sum_const,nsmul_eq_mul,cnt]
  decide


noncomputable def offered (S : Finset α) (B : Finset (Finset α)) (D Y : Finset α) :=
  (slots S B D).filter (fun H => Offer S B D H Y)

lemma Offer.size (o : Offer S B D H Y) (hs : H ∈ slots S B D) (yc : Y.card = 5) :
    (H ∪ Y).card = 7 ∧ (Y \ H).card = 1 := by
  have k := card_sdiff_add_card H Y
  have j := card_sdiff_add_card Y H
  rw [(mem_powersetCard.mp o.pos).2,yc] at k
  rw [union_comm Y,(mem_powersetCard.mp (valid_slot hs).1).2] at j
  omega

lemma Offer.omit_unique (a : Offer S B D H Y) (_b : Offer S B D K Y)
    (hs : H ∈ slots S B D) (ks : K ∈ slots S B D) (d : Hard S B D)
    (yc : Y.card = 5) (eq : Y \ H = Y \ K) : H = K := by
  by_contra ne
  obtain ⟨h,hd,_⟩ := valid_slot hs
  obtain ⟨k,kd,_⟩ := valid_slot ks
  have hc := (mem_powersetCard.mp h).2
  have kc := (mem_powersetCard.mp k).2
  obtain ⟨v,r⟩ := card_eq_one.mp (a.size hs yc).2
  have vr : v ∈ Y \ H := r.symm ▸ mem_singleton_self _
  have vk : v ∈ Y \ K := eq ▸ vr
  obtain ⟨vy,vh⟩ := mem_sdiff.mp vr
  have w : H ∪ K ⊆ D.erase v := by
    intro z hz
    exact mem_erase.mpr ⟨fun e => (mem_union.mp (e ▸ hz : v ∈ H ∪ K)).elim
      vh (mem_sdiff.mp vk).2,(union_subset hd kd) hz⟩
  have c := card_le_card w
  rw [card_erase_of_mem (a.ys vy)] at c
  have hi : D.card ≤ 8 := by rcases d.shape with ⟨x,_⟩|⟨x,_⟩ <;> omega
  have t : 5 ≤ (H ∩ K).card := by
    have q := card_union_add_card_inter H K
    omega
  have lo : (H ∩ K).card < 6 := by
    by_contra e
    exact ne ((eq_of_subset_of_card_le (show H ∩ K ⊆ H from inter_subset_left) (by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  obtain ⟨x,xh,nx,_⟩ := insert_gap (show (H ∩ K).card = 5 by omega) hc inter_subset_left
  have xy : x ∉ Y := fun l => nx (mem_inter.mpr ⟨xh,Classical.byContradiction fun n =>
    (mem_sdiff.mp (eq.symm ▸ mem_sdiff.mpr ⟨l,n⟩ : x ∈ Y \ H)).2 xh⟩)
  obtain ⟨U,u⟩ := slot_src hs
  have ux := u.hot_face ((mem_powersetCard.mp a.pos).1 (mem_sdiff.mpr ⟨xh,xy⟩))
  have py : H ∩ K ⊆ H.erase x := fun _ g =>
    mem_erase.mpr ⟨fun e => nx (e ▸ g), (mem_inter.mp g).1⟩
  have px : H.erase x = H ∩ K := (eq_of_subset_of_card_le py
    (by rw [card_erase_of_mem xh]; omega)).symm
  rw [px] at ux
  exact ne (ux.unique ⟨ux.link,mem_filter.mpr ⟨k,inter_subset_right⟩,
    (valid_slot ks).2.2,ux.sev⟩)

lemma offered_five (d : Hard S B D) (yc : Y.card = 5) :
    (offered S B D Y).card ≤ 5 := by
  have j : (offered S B D Y).card ≤ (Y.powersetCard 1).card := by
    refine card_le_card_of_injOn (fun H => Y \ H) ?_ ?_
    · intro H h
      obtain ⟨s,p⟩ := mem_filter.mp h
      exact mem_powersetCard.mpr ⟨sdiff_subset,(p.size s yc).2⟩
    intro H h K k eq
    obtain ⟨s,p⟩ := mem_filter.mp h
    obtain ⟨t,q⟩ := mem_filter.mp k
    exact p.omit_unique q s t d yc eq
  rw [card_powersetCard,yc] at j
  exact j

lemma offered_two (m : Model S B) (dc : D.card = 8) (yc : Y.card = 5)
    (u : (pool B D Y).card = 2) : (offered S B D Y).card ≤ 2 := by
  have sep : Disjoint Y (pool B D Y) := disjoint_left.mpr
    fun _ y t => (mem_sdiff.mp (mem_filter.mp t).1).2 y
  apply (space_bound (W := Y ∪ pool B D Y) m
    (by rw [card_union_of_disjoint sep,yc,u]) _ ?_).1
  intro H h
  obtain ⟨s,p⟩ := mem_filter.mp h
  obtain ⟨r,_,j⟩ := valid_slot s
  refine ⟨r,?_,j,p.high dc⟩
  intro x hx
  by_cases y : x ∈ Y
  · exact mem_union_left _ y
  exact mem_union_right _ (p.twins (mem_sdiff.mpr ⟨hx,y⟩))


def fixed (S : Finset α) (B : Finset (Finset α)) (Y : Finset α) : Prop :=
  degree B Y = 8 ∧ ∃ T ∈ extLevel S Y 6, degree B T = 8

lemma Offer.fixed (d : Hard S B D) (o : Offer S B D H Y) (b : fixed S B Y) :
    D.card = 8 ∧ degree B (D \ (H \ Y)) = 8 := by
  obtain ⟨yc,T,t,j⟩ := b
  obtain ⟨ts,yt⟩ := mem_filter.mp t
  have tc := (mem_powersetCard.mp ts).2
  have e : through B Y = through B T := by
    have cy := th_card B Y
    have ct := th_card B T
    exact (eq_of_subset_of_card_le (th_mono B yt) (by omega)).symm
  have td := d.cover (H := T) (by rw [← e]; exact th_mono _ o.ys)
  have sub : T ⊆ D \ (H \ Y) := by
    intro z zt
    refine mem_sdiff.mpr ⟨td zt,?_⟩
    intro n
    have r := (mem_filter.mp (o.twins n)).2
    have h := dmono B (insert_subset zt yt)
    have c := d.two
    rw [j,← th_card,r,th_card] at h
    omega
  have pd : H \ Y ⊆ D := o.twins.trans ((filter_subset _ _).trans sdiff_subset)
  have bound := card_le_card sub
  rw [card_sdiff_of_subset pd,(mem_powersetCard.mp o.pos).2,tc] at bound
  have dc : D.card = 8 := by rcases d.shape with ⟨c,_⟩|⟨c,_⟩ <;> omega
  have z := eq_of_subset_of_card_le sub (by
    rw [card_sdiff_of_subset pd,(mem_powersetCard.mp o.pos).2,dc,tc])
  exact ⟨dc,z ▸ j⟩

lemma Offer.triple (d : Hard S B D) (o : Offer S B D H Y) (yc : Y.card = 5)
    (p : (pool B D Y).card = 3) : D.card = 8 ∧ degree B (D \ (H \ Y)) = 2 := by
  have sub : pool B D Y ⊆ D \ Y := filter_subset _ _
  have c := card_le_card sub
  rw [card_sdiff_of_subset o.ys,p,yc] at c
  have dc : D.card = 8 := by rcases d.shape with ⟨e,_⟩|⟨e,_⟩ <;> omega
  have j : degree B D = 2 := by rcases d.shape with ⟨e,_⟩|⟨_,e⟩ <;> omega
  obtain ⟨z,v,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (H \ Y).card < (pool B D Y).card by rw [p,(mem_powersetCard.mp o.pos).2]; decide)
  obtain ⟨w,e⟩ := mem_filter.mp v
  obtain ⟨zd,zy⟩ := mem_sdiff.mp w
  have i : insert z Y ⊆ D \ (H \ Y) := insert_subset (mem_sdiff.mpr ⟨zd,n⟩)
    (fun _ h => mem_sdiff.mpr ⟨o.ys h,fun u => (mem_sdiff.mp u).2 h⟩)
  have eq := eq_of_subset_of_card_le i (by
    rw [card_insert_of_notMem zy,yc,card_sdiff_of_subset (o.twins.trans (sub.trans sdiff_subset)),
      dc,(mem_powersetCard.mp o.pos).2])
  rw [← eq,← th_card,e,th_card]
  exact ⟨dc,j⟩


noncomputable def unit (S : Finset α) (B : Finset (Finset α)) (D Y : Finset α) : ℤ :=
  if degree B D = 3 then 545768
  else if fixed S B Y then 117300
  else if (pool B D Y).card = 3 then 195500 else 234600

lemma pool_bounds (d : Hard S B D) (o : Offer S B D H Y) (yc : Y.card = 5) :
    2 ≤ (pool B D Y).card ∧ (pool B D Y).card ≤ 3 ∧
    (D.card = 7 → (pool B D Y).card = 2) := by
  have a := card_le_card o.twins
  rw [(mem_powersetCard.mp o.pos).2] at a
  have b := card_le_card (show pool B D Y ⊆ D \ Y from filter_subset _ _)
  rw [card_sdiff_of_subset o.ys,yc] at b
  rcases d.shape with ⟨e,_⟩|⟨e,_⟩ <;> omega

lemma tickets_upper (m : Model S B) (d : Hard S B D) (yc : Y.card = 5)
    (ne : (offered S B D Y).Nonempty) :
    (∑ H ∈ slots S B D, ticket S B D H Y) ≤
      5*((pool B D Y).card : ℤ)*unit S B D Y := by
  have e : (∑ H ∈ slots S B D, ticket S B D H Y) =
      ∑ H ∈ offered S B D Y, price B D H Y := by
    unfold ticket offered
    rw [sum_filter]
  rw [e]
  obtain ⟨H,h⟩ := ne
  have o := (mem_filter.mp h).2
  obtain ⟨lo,hi,c⟩ := pool_bounds d o yc
  have n := offered_five d yc
  have bound : ∀ v : ℤ, (∀ K ∈ offered S B D Y, price B D K Y ≤ v) →
      (∑ K ∈ offered S B D Y, price B D K Y) ≤ (offered S B D Y).card * v := by
    intro v p
    have t := sum_le_sum p
    rw [sum_const,nsmul_eq_mul] at t
    exact t
  rcases d.shape with ⟨s,j⟩|⟨s,j⟩
  · have nf : ¬ fixed S B Y := fun y => by have := (o.fixed d y).1; omega
    unfold unit
    rw [c s]
    rcases j with j|j
    · have t := bound 1091536 (by intro _ _; simp [price,s,j])
      simp only [j,ite_true]
      omega
    have t := bound 469200 (by intro _ _; simp [price,s,j])
    simp [j,nf]
    omega
  have u : ∀ K ∈ offered S B D Y, price B D K Y ≤ 1173000 := by
    intro K _
    simp only [price,s,show (8:ℕ) ≠ 7 by decide,ite_false]
    split <;> decide
  have cheap : fixed S B Y ∨ (pool B D Y).card = 3 →
      (∑ K ∈ offered S B D Y, price B D K Y) ≤ (offered S B D Y).card * (586500:ℤ) := by
    intro cheap
    apply bound
    intro K k
    have b := (mem_filter.mp k).2
    rcases cheap with fix|trip
    · simp [price,s,(b.fixed d fix).2]
    simp [price,s,(b.triple d yc trip).2]
  unfold unit
  by_cases p : (pool B D Y).card = 3
  · have b := cheap (.inr p)
    have nf : ¬ fixed S B Y := by
      intro fix
      have i := (o.fixed d fix).2
      have r := (o.triple d yc p).2
      omega
    simp [j,nf,p]
    omega
  have c2 : (pool B D Y).card = 2 := by omega
  have two := offered_two m s yc c2
  by_cases fix : fixed S B Y
  · have b := cheap (.inl fix)
    simp [j,fix,c2]
    omega
  have t := bound 1173000 u
  simp [j,fix,c2]
  omega


noncomputable def mainFee (S : Finset α) (B : Finset (Finset α)) (H : Finset α) : ℤ :=
  if paired S B H then 1407600 else 545768

noncomputable def gap (S : Finset α) (B : Finset (Finset α)) (H : Finset α) : ℤ :=
  5 * (f B H * rate S B H - (6 - f B H)*mainFee S B H)

noncomputable def request (S : Finset α) (B : Finset (Finset α)) (D H : Finset α) : ℤ :=
  if D.card = 8 then gap S B H else ((hot B H).card.choose 2 : ℤ) * flatPrice B D

lemma pair_gap (d : Hard S B D) (dc : D.card = 8) (s : H ∈ slots S B D) :
    request S B D H =
      1173000*(2*f B H) - 1173000*(6*(6-f B H)) := by
  obtain ⟨U,a⟩ := slot_src s
  have j : degree B D = 2 := by rcases d.shape with ⟨c,_⟩|⟨c,_⟩ <;> omega
  have t : D ∈ extLevel S H 8 := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨d.inside,dc⟩,(valid_slot s).2.1⟩
  have p : paired S B H := ⟨D,t,j⟩
  have c := (a.eight t j.ge).2.1
  rw [request,ite_eq_left dc,gap,rate,c,mainFee,ite_eq_left p]
  simp only [show (2:ℕ) ≠ 1 by decide,ite_false]
  omega

theorem frame_balance (m : Model S B) (d : Hard S B D) :
    (∑ H ∈ slots S B D, request S B D H) ≤ ∑ H ∈ slots S B D, revenue S B D H := by
  rcases d.shape with ⟨c,_⟩|⟨c,_⟩
  · apply sum_le_sum
    intro H h
    simp only [request,c,show (7:ℕ) ≠ 8 by decide,ite_false]
    exact plain_lower m d c h
  have t := paired_balance m c (slots S B D) (fun _ h => valid_slot h)
  rw [sum_add_distrib] at t
  have w : (∑ H ∈ slots S B D, 1173000*((good B (slots S B D) D H).card : ℤ)) ≤
      ∑ H ∈ slots S B D, revenue S B D H := by
    apply sum_le_sum
    intro H h
    rw [mul_comm]
    exact revenue_bound _ _ _ _ _ _ (fun _ k => paired_fiber m d c h k)
  rw [← mul_sum] at w
  rw [sum_congr rfl (show ∀ H ∈ slots S B D, request S B D H =
      1173000*(2*f B H) - 1173000*(6*(6-f B H)) from fun _ h => pair_gap d c h),
      sum_sub_distrib]
  simp only [← mul_sum] at t ⊢
  omega

lemma Seven.plain_gap (a : Seven S B U H) (p : ¬paired S B H) :
    gap S B H ≤
      ∑ z ∈ reps S B H, ((hot B H).card.choose 2 : ℤ) * flatPrice B (insert z H) := by
  have r := f_range B (mem_powersetCard.mp (mem_filter.mp a.hc).1).2
  have t : 5*(2*f B H-6) ≤ 2*((hot B H).card.choose 2 : ℤ) := by
    unfold f at *
    have b : (hot B H).card ≤ 3 ∨ (hot B H).card = 4 ∨
        (hot B H).card = 5 ∨ (hot B H).card = 6 := by omega
    rcases b with b|b|b|b
    · omega
    all_goals rw [b]; decide
  rw [gap,mainFee,ite_eq_right p,rate]
  rcases a.classify with ⟨e,k⟩|⟨e,k⟩
  · have u : ∀ z ∈ reps S B H, ((hot B H).card.choose 2 : ℤ) * flatPrice B (insert z H) =
        ((hot B H).card.choose 2 : ℤ) * 1091536 := by
      intro z v
      rw [flatPrice,ite_eq_left (k z v)]
    rw [sum_congr rfl u,sum_const,nsmul_eq_mul,e,ite_eq_left rfl]
    omega
  have u : ∀ z ∈ reps S B H, ((hot B H).card.choose 2 : ℤ) * flatPrice B (insert z H) =
      ((hot B H).card.choose 2 : ℤ) * 469200 := by
    intro z v
    simp [flatPrice,k z v]
  rw [sum_congr rfl u,sum_const,nsmul_eq_mul,e]
  simp only [show (2:ℕ) ≠ 1 by decide,ite_false,Nat.cast_ofNat]
  omega

lemma Seven.request_bound (a : Seven S B U H) :
    gap S B H ≤
      ∑ D ∈ (frames S B).filter (fun D => H ∈ slots S B D), request S B D H := by
  have s := (mem_filter.mp a.hc).1
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp s
  have ah : H ∈ anchors S B := mem_filter.mpr ⟨s,_,a⟩
  by_cases p : paired S B H
  · obtain ⟨D,t,j⟩ := p
    have hard := a.hard8 t j
    obtain ⟨r,i⟩ := mem_filter.mp t
    have dc := (mem_powersetCard.mp r).2
    have u : H ∈ slots S B D := mem_filter.mpr ⟨ah,i,.inl dc⟩
    have h : D ∈ (frames S B).filter (fun D => H ∈ slots S B D) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hard.inside,hard⟩,u⟩
    rw [sum_eq_single_of_mem D h,request,ite_eq_left dc]
    intro E e n
    obtain ⟨v,k⟩ := mem_filter.mp e
    have b := (mem_filter.mp v).2
    obtain ⟨_,z,g⟩ := mem_filter.mp k
    have ec := g.resolve_right (fun np => np ⟨D,t,j⟩)
    have et : E ∈ extLevel S H 8 := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨b.inside,ec⟩,z⟩
    exact (n ((a.eight et b.two.1).1.trans (a.eight t j.ge).1.symm)).elim
  let R := (reps S B H).image (fun z => insert z H)
  have sub : R ⊆ (frames S B).filter (fun D => H ∈ slots S B D) := by
    intro D d
    obtain ⟨z,k,rfl⟩ := mem_image.mp d
    have b := a.hard7 p k
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr b.inside,b⟩,
      mem_filter.mpr ⟨ah,subset_insert _ _,Or.inr p⟩⟩
  have inj : Set.InjOn (fun z => insert z H) ↑(reps S B H) := by
    intro x hx y _ eq
    change insert x H = insert y H at eq
    exact (mem_insert.mp (eq ▸ mem_insert_self x H : x ∈ insert y H)).resolve_right
      (mem_sdiff.mp (mem_filter.mp hx).1).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun D => request S B D H) sub ?_)
  · unfold R
    rw [sum_image inj]
    refine (a.plain_gap p).trans ?_
    apply sum_le_sum
    intro z r
    have nz := (mem_sdiff.mp (mem_filter.mp r).1).2
    simp [request,card_insert_of_notMem nz,hc]
  intro D d _
  obtain ⟨e,h⟩ := mem_filter.mp d
  have b := (mem_filter.mp e).2
  have n : D.card ≠ 8 := by
    intro c
    have t : D ∈ extLevel S H 8 := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨b.inside,c⟩,(valid_slot h).2.1⟩
    exact p ⟨D,t,(a.eight t b.two.1).2.2⟩
  rw [request,ite_eq_right n]
  exact mul_nonneg (Int.natCast_nonneg _) (by unfold flatPrice; split <;> decide)

theorem revenue_total (m : Model S B) :
    (∑ H ∈ anchors S B, gap S B H) ≤
      ∑ D ∈ frames S B, ∑ H ∈ slots S B D, revenue S B D H := by
  refine le_trans ?_ (sum_le_sum fun D h => frame_balance m (mem_filter.mp h).2)
  unfold slots
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro H h
  obtain ⟨U,a⟩ := (mem_filter.mp h).2
  have t := a.request_bound
  rw [sum_filter] at t
  simpa only [slots,mem_filter,h,true_and] using t


noncomputable def live (S : Finset α) (B : Finset (Finset α)) (Y : Finset α) :=
  (frames S B).filter (fun D => (offered S B D Y).Nonempty)

lemma live_info (l : Link S B Y) (v : D ∈ live S B Y) :
    Hard S B D ∧ Y ⊆ D ∧ ordinary S B Y ∧ 2 ≤ (pool B D Y).card ∧
      (pool B D Y).card ≤ 3 ∧ (D.card = 7 → (pool B D Y).card = 2) := by
  obtain ⟨j,H,h⟩ := mem_filter.mp v
  have d := (mem_filter.mp j).2
  have o := (mem_filter.mp h).2
  exact ⟨d,o.ys,o.ord,pool_bounds d o (mem_powersetCard.mp l.face).2⟩

def cls (B : Finset (Finset α)) (D Y : Finset α) :=
  (pool B D Y).image (fun x => insert x Y)

noncomputable def tiny (S : Finset α) (B : Finset (Finset α)) (Y : Finset α) :=
  (live S B Y).biUnion (fun D => cls B D Y)

noncomputable def sixes (S : Finset α) (B : Finset (Finset α)) (Y : Finset α) :=
  (anchors S B).filter (fun H => Y ⊆ H ∧ degree B Y ≠ 7)

noncomputable def marks (S : Finset α) (B : Finset (Finset α)) (Y : Finset α) :=
  fours S B Y ∪ sixes S B Y ∪ tiny S B Y

def core (S : Finset α) (B : Finset (Finset α)) (T : Finset α) :=
  S.filter (fun x => ∀ X ∈ through B T, x ∈ X)

noncomputable def fee (S : Finset α) (B : Finset (Finset α)) (Y T : Finset α) : ℤ :=
  if w B T = 4 then 918680 else if w B T = 6 then mainFee S B T
  else unit S B (core S B T) Y

noncomputable def bill (S : Finset α) (B : Finset (Finset α)) (Y : Finset α) : ℤ :=
  183736*((groups S B Y).card : ℤ) + ∑ T ∈ marks S B Y, fee S B Y T

lemma cls_card (B : Finset (Finset α)) (D Y : Finset α) :
    (cls B D Y).card = (pool B D Y).card := by
  apply card_image_of_injOn
  intro x hx y _ eq
  change insert x Y = insert y Y at eq
  exact (mem_insert.mp (eq ▸ mem_insert_self x Y : x ∈ insert y Y)).resolve_right
    (mem_sdiff.mp (mem_filter.mp hx).1).2

lemma cls_info (l : Link S B Y) (v : D ∈ live S B Y) (t : H ∈ cls B D Y) :
    H ∈ extLevel S Y 6 ∧ H ⊆ D ∧ through B H = through B D ∧ core S B H = D ∧
    (w B H = 1 ∨ w B H = 2) ∧ fee S B Y H = unit S B D Y := by
  obtain ⟨d,p,_⟩ := live_info l v
  obtain ⟨x,m,rfl⟩ := mem_image.mp t
  obtain ⟨k,e⟩ := mem_filter.mp m
  obtain ⟨xd,xy⟩ := mem_sdiff.mp k
  have r : core S B (insert x Y) = D := by
    unfold core
    rw [e]
    apply Subset.antisymm
    · apply d.cover
      intro Z z
      exact mem_filter.mpr ⟨(mem_filter.mp z).1, fun _ h => (mem_filter.mp h).2 Z z⟩
    exact fun _ y => mem_filter.mpr ⟨d.inside y,fun _ z => (mem_filter.mp z).2 y⟩
  have i : w B (insert x Y) = 1 ∨ w B (insert x Y) = 2 := by
    rw [w,← th_card,e,th_card]
    have j := d.two
    omega
  obtain ⟨ys,yc⟩ := mem_powersetCard.mp l.face
  exact ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨insert_subset (d.inside xd) ys,by rw [card_insert_of_notMem xy,yc]⟩,subset_insert _ _⟩,
    insert_subset xd p,e,r,i,by rcases i with i|i <;> simp [fee,r,i]⟩

lemma cls_partner (l : Link S B Y) (v : D ∈ live S B Y) (t : H ∈ cls B D Y) :
    ∃ K ∈ cls B D Y, K ≠ H ∧ through B H = through B K ∧
      (w B H = 2 → ∀ X ∈ through B H, ∀ Z ∈ through B H, X ≠ Z → X ∩ Z = H ∪ K) := by
  obtain ⟨d,_,_,big,_⟩ := live_info l v
  have c : 1 < (cls B D Y).card := by rw [cls_card]; omega
  obtain ⟨K,k,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({H} : Finset (Finset α)).card < (cls B D Y).card by rw [card_singleton]; exact c)
  have ne : K ≠ H := fun h => n (mem_singleton.mpr h)
  obtain ⟨u,hd,e,_,_,_⟩ := cls_info l v t
  obtain ⟨r,kd,g,_,_,_⟩ := cls_info l v k
  refine ⟨K,k,ne,e.trans g.symm,?_⟩
  intro w2 X x Z z a
  rw [w,← th_card,e,th_card] at w2
  have dc : D.card = 7 := by rcases d.shape with ⟨s,_⟩|⟨s,_⟩ <;> omega
  have q := (mem_powersetCard.mp (mem_filter.mp
    (coextension l u (mem_erase.mpr ⟨ne,r⟩)).1).1).2
  have eq := eq_of_subset_of_card_le (union_subset hd kd) (by omega)
  rw [e] at x z
  exact (d.meet X x Z z a).trans eq.symm


lemma seen_four (l : Link S B Y) (h : H ∈ fours S B Y) :
    H ∈ extLevel S Y 6 ∧ w B H = 4 ∧ fee S B Y H = 918680 ∧
      largeMark S B H ∧ ordinary S B Y := by
  have a := (mem_filter.mp h).2
  obtain ⟨c,⟨U,u,g⟩,k,o⟩ := a.info l
  refine ⟨a.ext,c,by simp [fee,c],⟨Or.inl c,_,u,.inl ⟨c,g⟩⟩,?_,?_⟩
  · rintro ⟨_,b⟩
    have := b.six
    omega
  rintro ⟨K,b⟩
  exact o b.sev K b.hc (by rw [w,b.cen]; decide)

lemma seen_six (_l : Link S B Y) (h : H ∈ sixes S B Y) :
    H ∈ extLevel S Y 6 ∧ w B H = 6 ∧ fee S B Y H = mainFee S B H ∧
      largeMark S B H ∧ ordinary S B Y ∧
      ((∃ D ∈ extLevel S H 7, 3 ≤ degree B D) → mainFee S B H = 545768) := by
  obtain ⟨k,s,n⟩ := mem_filter.mp h
  obtain ⟨hs,U,a⟩ := mem_filter.mp k
  have u := (mem_filter.mp a.hc).2
  have c : w B H = 6 := by rw [w,a.cen]; decide
  have sub : H ∈ extLevel S Y 6 := mem_filter.mpr ⟨hs,s⟩
  have high : 8 ≤ degree B Y := by
    have z := dmono B s
    rw [a.cen] at z
    omega
  refine ⟨sub,c,by simp [fee,c],⟨Or.inr c,U,mem_powersetCard.mpr
    ⟨u,(mem_powersetCard.mp a.link.face).2⟩,.inr ⟨c,a.sev⟩⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨_,b⟩
    have := b.six
    omega
  · rintro ⟨_,b⟩
    exact n b.sev
  rintro ⟨D,d,j⟩
  have plain : ¬paired S B H := by
    rintro ⟨E,e,t⟩
    obtain ⟨dh,p⟩ := mem_filter.mp d
    obtain ⟨ds,dc⟩ := mem_powersetCard.mp dh
    have hc := (mem_powersetCard.mp hs).2
    obtain ⟨z,zd,zh⟩ := exists_mem_notMem_of_card_lt_card (show H.card < D.card by omega)
    have z3 := dmono B (insert_subset zd p)
    have r : z ∈ reps S B H := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨ds zd,zh⟩,by rw [w];omega⟩
    have two := (a.eight e t.ge).2.1
    rcases a.classify with ⟨one,_⟩|⟨_,b⟩
    · omega
    rw [b z r] at z3
    omega
  rw [mainFee,ite_eq_right plain]

lemma tiny_weight (l : Link S B Y) (t : H ∈ tiny S B Y) :
    H ∈ extLevel S Y 6 ∧ (w B H = 1 ∨ w B H = 2) ∧ ordinary S B Y := by
  obtain ⟨D,d,h⟩ := mem_biUnion.mp t
  obtain ⟨u,_,_,_,z,_⟩ := cls_info l d h
  exact ⟨u,z,(live_info l d).2.2.1⟩

lemma tiny_iff (l : Link S B Y) (h : H ∈ marks S B Y) :
    H ∈ tiny S B Y ↔ (w B H = 1 ∨ w B H = 2) := by
  refine ⟨fun t => (tiny_weight l t).2.1,?_⟩
  intro k
  rcases mem_union.mp h with a|b
  · rcases mem_union.mp a with u|v
    · have := (seen_four l u).2.1; omega
    have := (seen_six l v).2.1; omega
  exact b

lemma tiny_pair (l : Link S B Y) (t : H ∈ tiny S B Y) :
    ∃ K ∈ tiny S B Y, K ≠ H ∧ through B H = through B K ∧
      (w B H = 2 → ∀ X ∈ through B H, ∀ Z ∈ through B H, X ≠ Z → X ∩ Z = H ∪ K) := by
  obtain ⟨D,d,h⟩ := mem_biUnion.mp t
  obtain ⟨K,k,r⟩ := cls_partner l d h
  exact ⟨K,mem_biUnion.mpr ⟨D,d,k⟩,r⟩

theorem marked (l : Link S B Y) :
    Marked S B (marks S B Y) Y (groups S B Y).card := by
  obtain ⟨g,r⟩ := Group.bound l
  refine ⟨?_,?_,?_,?_,Int.natCast_nonneg _,g,r,fun t => Group.profile l (by omega)⟩
  · intro H h
    rcases mem_union.mp h with p|q
    · rcases mem_union.mp p with a|b
      · exact (seen_four l a).1
      exact (seen_six l b).1
    exact (tiny_weight l q).1
  · intro H h
    rcases mem_union.mp h with p|q
    · rcases mem_union.mp p with a|b
      · exact .inr (.inr (.inl (seen_four l a).2.1))
      exact .inr (.inr (.inr (seen_six l b).2.1))
    have := (tiny_weight l q).2.1
    omega
  · intro H h
    obtain ⟨p,r⟩ := mem_filter.mp h
    obtain ⟨K,k,n,e,_⟩ := tiny_pair l ((tiny_iff l p).2 r)
    exact ⟨K,mem_filter.mpr ⟨mem_union_right _ k,(tiny_weight l k).2.1⟩,n,e⟩
  intro H h r
  rcases mem_union.mp h with p|q
  · rcases mem_union.mp p with a|b
    · exact (seen_four l a).2.2.2.1
    exact (seen_six l b).2.2.2.1
  have := (tiny_weight l q).2.1
  omega

theorem labels (l : Link S B Y) :
    Labels S B (marks S B Y) Y (groups S B Y).card (fee S B Y) := by
  refine ⟨marked l,?_,?_,?_,?_⟩
  · intro H h
    rcases mem_union.mp h with p|q
    · rcases mem_union.mp p with a|b
      · obtain ⟨_,i,j,_⟩ := seen_four l a
        rw [i,j,LocalCost.fee]
        decide
      obtain ⟨_,i,j,_⟩ := seen_six l b
      rw [i,j,mainFee]
      split <;> decide
    obtain ⟨D,d,k⟩ := mem_biUnion.mp q
    obtain ⟨_,_,e,_,v,z⟩ := cls_info l d k
    rw [z,unit]
    rcases v with i|i
    · have r : degree B D = 2 := by rw [w,← th_card,e,th_card] at i; omega
      rw [r,i]
      simp only [show (2:ℤ) ≠ 3 by decide,ite_false]
      split <;> [decide;split <;> decide]
    have r : degree B D = 3 := by rw [w,← th_card,e,th_card] at i; omega
    rw [r,i,ite_eq_left rfl]
    decide
  · intro g3 v H mh h
    obtain ⟨V,m,e⟩ := v
    have f : fixed S B Y := ⟨by rw [g] at g3; omega,V,m,by rw [w] at e; omega⟩
    obtain ⟨D,d,k⟩ := mem_biUnion.mp ((tiny_iff l mh).2 (.inl h))
    obtain ⟨_,_,eq,_,_,z⟩ := cls_info l d k
    have n : degree B D = 2 := by rw [w,← th_card,eq,th_card] at h; omega
    simp [z,unit,n,f]
  · intro H h r j
    rcases mem_union.mp h with p|q
    · rcases mem_union.mp p with a|b
      · have := (seen_four l a).2.1; omega
      obtain ⟨_,_,t,_,_,u⟩ := seen_six l b
      rw [t,u j]
    have := (tiny_weight l q).2.1; omega
  intro H h w2
  obtain ⟨K,k,n,e,i⟩ := tiny_pair l ((tiny_iff l h).2 (.inr w2))
  exact ⟨K,mem_union_right _ k,n,e,i w2⟩

theorem ordinary_caps (l : Link S B Y) (o : ordinary S B Y) (H : Finset α)
    (h : H ∈ extLevel S Y 6) :
    (g B Y = 1 → w B H ≤ 3) ∧ (g B Y = 2 → w B H ≤ 5) := by
  have j := sum_cap l h
  have t := w_le B (mem_filter.mp h).2
  unfold g w at *
  constructor
  · intro u
    by_contra n
    exact o.1 ⟨H,l,h,by omega,by omega⟩
  intro u
  by_contra n
  exact o.2 ⟨H,l,h,by omega,by omega⟩


lemma unpaired_fee {T : Finset α} (h : w B T = 6)
    (c : ∀ D ∈ extLevel S T 8, degree B D ≤ 1) : fee S B U T ≤ 545768 := by
  have u : ¬paired S B T := by
    rintro ⟨D,d,j⟩
    have := c D d
    omega
  simp [fee,h,mainFee,u]

lemma tiny_receipts (l : Link S B Y) :
    (∑ D ∈ frames S B, ∑ H ∈ slots S B D, ticket S B D H Y) ≤
    5 * ∑ T ∈ tiny S B Y, fee S B Y T := by
  have pd : (live S B Y : Set (Finset α)).PairwiseDisjoint (fun D => cls B D Y) := by
    intro D d E e ne
    exact disjoint_left.mpr fun _ t v => ne
      ((cls_info l d t).2.2.2.1.symm.trans (cls_info l e v).2.2.2.1)
  have pr : (∑ D ∈ live S B Y, ∑ H ∈ slots S B D, ticket S B D H Y) =
      ∑ D ∈ frames S B, ∑ H ∈ slots S B D, ticket S B D H Y := by
    refine sum_subset (filter_subset _ _) ?_
    intro D d n
    apply sum_eq_zero
    intro H h
    exact ite_eq_right (fun o => n (mem_filter.mpr ⟨d,H,mem_filter.mpr ⟨h,o⟩⟩))
  rw [← pr,tiny,sum_biUnion pd,mul_sum]
  apply sum_le_sum
  intro D d
  have b := tickets_upper (show Model S B from ⟨l.ground,l.fit,l.cover⟩)
    (live_info l d).1 (mem_powersetCard.mp l.face).2 (mem_filter.mp d).2
  have p : ∀ T ∈ cls B D Y, fee S B Y T = unit S B D Y := fun _ t => (cls_info l d t).2.2.2.2.2
  rw [sum_congr rfl p,sum_const,nsmul_eq_mul,cls_card,← mul_assoc]
  exact b

theorem tiny_total (m : Model S B) :
    (∑ H ∈ anchors S B, gap S B H) ≤
      5 * ∑ Y ∈ S.powersetCard 5, ∑ T ∈ tiny S B Y, fee S B Y T := by
  refine (revenue_total m).trans ?_
  have w : ∀ D ∈ frames S B, (∑ H ∈ slots S B D, revenue S B D H) =
      ∑ Y ∈ S.powersetCard 5, ∑ H ∈ slots S B D, ticket S B D H Y := by
    intro D _
    unfold revenue
    rw [sum_comm]
  rw [sum_congr rfl w,sum_comm,mul_sum]
  exact sum_le_sum fun _ y => tiny_receipts (m.lk y)

lemma split_bill (l : Link S B Y) :
    bill S B Y = 183736*(((groups S B Y).card : ℤ) + 5*(fours S B Y).card) +
      (∑ T ∈ sixes S B Y, mainFee S B T) + ∑ T ∈ tiny S B Y, fee S B Y T := by
  have d : Disjoint (fours S B Y) (sixes S B Y) := by
    apply disjoint_left.mpr
    intro H h k
    have := (seen_four l h).2.1
    have := (seen_six l k).2.1
    omega
  have e : Disjoint (fours S B Y ∪ sixes S B Y) (tiny S B Y) := by
    apply disjoint_left.mpr
    intro H h k
    have p := (tiny_weight l k).2.1
    rcases mem_union.mp h with a|b
    · have := (seen_four l a).2.1; omega
    have := (seen_six l b).2.1; omega
  have p : ∀ T ∈ fours S B Y, fee S B Y T = 918680 := fun _ h => (seen_four l h).2.2.1
  have q : ∀ T ∈ sixes S B Y, fee S B Y T = mainFee S B T :=
    fun _ h => (seen_six l h).2.2.1
  rw [bill,marks,sum_union e,sum_union d,sum_congr rfl p,sum_congr rfl q,sum_const,nsmul_eq_mul]
  change 183736*((groups S B Y).card : ℤ) +
    (((fours S B Y).card : ℤ)*918680 + (∑ T ∈ sixes S B Y, mainFee S B T) +
      ∑ T ∈ tiny S B Y, fee S B Y T) = _
  omega


noncomputable def special (S : Finset α) (B : Finset (Finset α)) (Y : Finset α) :=
  (anchors S B).filter (fun H => Y ⊆ H ∧ degree B Y = 7)

noncomputable def debt (S : Finset α) (B : Finset (Finset α)) (Y : Finset α) :=
  183736 * owes S B Y + ∑ H ∈ special S B Y, rate S B H

lemma special_iff (l : Link S B Y) : H ∈ special S B Y ↔ Seven S B Y H := by
  constructor
  · intro h
    obtain ⟨a,y,d⟩ := mem_filter.mp h
    obtain ⟨b,_,u⟩ := mem_filter.mp a
    exact ⟨l,mem_filter.mpr ⟨b,y⟩,u.cen,d⟩
  intro a
  obtain ⟨k,t⟩ := mem_filter.mp a.hc
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨k,_,a⟩,t,a.sev⟩

theorem ordinary_debt (l : Link S B Y) (o : ordinary S B Y) : debt S B Y = 0 := by
  have v : special S B Y = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ h => o.2 ⟨_,(special_iff l).mp h⟩
  rw [debt,owes,ite_eq_right o.1,v,sum_empty]
  decide

theorem exceptional (l : Link S B Y) (o : ¬ordinary S B Y) :
    (g B Y = 1 ∨ g B Y = 2) ∧ bill S B Y = 0 ∧ 0 ≤ scaledCost S B Y + debt S B Y := by
  have z : marks S B Y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro H h
    rcases mem_union.mp h with p|q
    · rcases mem_union.mp p with a|b
      · exact o (seen_four l a).2.2.2.2
      exact o (seen_six l b).2.2.2.2.1
    exact o (tiny_weight l q).2.2
  have g0 : g B Y = 1 ∨ g B Y = 2 := by
    by_cases a : ∃ H, Six S B Y H
    · obtain ⟨H,h⟩ := a
      exact .inl (by rw [g,h.six]; decide)
    obtain ⟨H,h⟩ := Classical.byContradiction
      (show (¬∃ H, Seven S B Y H) → False from fun n => o ⟨a,n⟩)
    exact .inr (by rw [g,h.sev]; decide)
  have b := (Group.bound l).2
  have count : (groups S B Y).card = 0 := by omega
  refine ⟨g0,by rw [bill,z,sum_empty,count];decide,?_⟩
  by_cases a : ∃ H, Six S B Y H
  · have q : special S B Y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro K k
      obtain ⟨_,h⟩ := a
      have p := h.six
      have r := ((special_iff l).mp k).sev
      omega
    rw [debt,owes,ite_eq_left a,q,sum_empty]
    obtain ⟨_,h⟩ := a
    have k := (low_degree l (by rw [g,h.six];decide)).2
    omega
  obtain ⟨H,h⟩ := Classical.byContradiction
    (show (¬∃ H, Seven S B Y H) → False from fun n => o ⟨a,n⟩)
  have v : special S B Y = {H} := by
    ext K
    rw [special_iff l,mem_singleton]
    exact ⟨fun t => t.unique h,fun e => e.symm ▸ h⟩
  rw [debt,owes,ite_eq_right a,v,sum_singleton,mul_zero,zero_add]
  exact h.cost

lemma face_counts (B : Finset (Finset α)) (hs : H ∈ S.powersetCard 6) :
    (((S.powersetCard 5).filter (fun Y => Y ⊆ H ∧ degree B Y = 7)).card : ℤ) = f B H ∧
    (((S.powersetCard 5).filter (fun Y => Y ⊆ H ∧ degree B Y ≠ 7)).card : ℤ) = 6-f B H := by
  obtain ⟨h,c⟩ := mem_powersetCard.mp hs
  have split : (S.powersetCard 5).filter (fun Y => Y ⊆ H ∧ degree B Y = 7) =
      (H.powersetCard 5).filter (fun Y => degree B Y = 7) := by
    ext Y
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun t => ⟨⟨t.2.1,t.1.2⟩,t.2.2⟩,fun t => ⟨⟨t.1.1.trans h,t.1.2⟩,t.1.1,t.2⟩⟩
  have split' : (S.powersetCard 5).filter (fun Y => Y ⊆ H ∧ degree B Y ≠ 7) =
      (H.powersetCard 5).filter (fun Y => degree B Y ≠ 7) := by
    ext Y
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun t => ⟨⟨t.2.1,t.1.2⟩,t.2.2⟩,fun t => ⟨⟨t.1.1.trans h,t.1.2⟩,t.1.1,t.2⟩⟩
  have q : (H.powersetCard 5).filter (fun Y => degree B Y = 7) = (hot B H).image H.erase := by
    ext Y
    constructor
    · intro y
      obtain ⟨t,r⟩ := mem_filter.mp y
      obtain ⟨p,k⟩ := mem_powersetCard.mp t
      obtain ⟨x,xh,n,e⟩ := insert_gap k c p
      have z : H.erase x = Y := by rw [e,erase_insert n]
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨xh,by rw [z,r]⟩,z⟩
    intro y
    obtain ⟨x,r,rfl⟩ := mem_image.mp y
    obtain ⟨a,b⟩ := mem_filter.mp r
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem a,c]⟩,b⟩
  have inj : Set.InjOn H.erase ↑(hot B H) :=
    fun _ a _ _ e => (erase_inj H (mem_filter.mp a).1).mp e
  have r := card_filter_add_card_filter_not (s := H.powersetCard 5) (fun Y => degree B Y = 7)
  rw [q,card_image_of_injOn inj,card_powersetCard,c,show (6:ℕ).choose 5 = 6 by decide] at r
  change (hot B H).card + ((H.powersetCard 5).filter (fun Y => degree B Y ≠ 7)).card = 6 at r
  rw [split,split',q,card_image_of_injOn inj,f]
  omega


lemma debit_total (S : Finset α) (B : Finset (Finset α)) :
    (∑ Y ∈ S.powersetCard 5, ∑ H ∈ special S B Y, rate S B H) =
      ∑ H ∈ anchors S B, f B H * rate S B H := by
  unfold special
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro H h
  rw [← sum_filter,sum_const,nsmul_eq_mul,(face_counts B (mem_filter.mp h).1).1]

lemma direct_total (S : Finset α) (B : Finset (Finset α)) :
    (∑ Y ∈ S.powersetCard 5, ∑ H ∈ sixes S B Y, mainFee S B H) =
      ∑ H ∈ anchors S B, (6-f B H) * mainFee S B H := by
  unfold sixes
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro H h
  rw [← sum_filter,sum_const,nsmul_eq_mul,(face_counts B (mem_filter.mp h).1).2]

/-- All exceptional debts are covered simultaneously. Both sides use the original
    136000 multiple, with no fractional tickets left in the conclusion. -/
theorem balance (m : Model S B) :
    (∑ U ∈ S.powersetCard 5, debt S B U) ≤ ∑ U ∈ S.powersetCard 5, bill S B U := by
  have six := six_balance S B
  have seven := tiny_total m
  unfold gap at seven
  rw [← mul_sum,sum_sub_distrib] at seven
  unfold debt
  rw [sum_add_distrib,← mul_sum,debit_total,sum_congr rfl (fun Y y => split_bill (m.lk y)),
    sum_add_distrib,sum_add_distrib,direct_total,← mul_sum]
  omega

end Route

namespace Route
open Finset GlobalCounting LocalCost
open scoped Classical
variable {α : Type*} [DecidableEq α] {S U X Y T D M : Finset α}
  {B A G : Finset (Finset α)}

def edge (X Y : Finset α) : ℤ := if (X ∩ Y).card = 3 then 1 else 0
def edges (A C : Finset (Finset α)) : ℤ := ∑ X ∈ A, ∑ Y ∈ C, edge X Y
def patch (G : Finset (Finset α)) := G.biUnion (fun X => X.powersetCard 4)

lemma edge_symm (A C : Finset (Finset α)) : edges A C = edges C A := by
  unfold edges
  rw [sum_comm]
  simp only [edge,inter_comm]

lemma edge_le (X Y : Finset α) : edge X Y ≤ 1 := by unfold edge; split <;> decide
lemma edge_nn (X Y : Finset α) : 0 ≤ edge X Y := by unfold edge; split <;> decide

lemma group_neighbor_le (xc : X.card = 4) (yc : Y.card = 5) (nx : X ∉ Y.powersetCard 4) :
    (∑ Z ∈ Y.powersetCard 4, edge X Z) ≤ 2 := by
  have n : ¬ X ⊆ Y := fun p => nx (mem_powersetCard.mpr ⟨p,xc⟩)
  have d : (X ∩ Y).card < 4 := by
    by_contra h
    exact n ((eq_of_subset_of_card_le (show X ∩ Y ⊆ X from inter_subset_left) (by omega)).symm ▸ inter_subset_right)
  let F := (Y.powersetCard 4).filter (fun Z => (X ∩ Z).card = 3)
  have sub : ∀ Z ∈ F, X ∩ Y ⊆ Z := by
    intro Z z
    obtain ⟨h,c⟩ := mem_filter.mp z
    have s := (mem_powersetCard.mp h).1
    have e : X ∩ Z = X ∩ Y :=
      eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) s) (by omega)
    rw [← e]
    exact inter_subset_right
  have b : F.card ≤ (Y \ (X ∩ Y)).card := by
    apply card_le_card_of_surjOn Y.erase
    intro Z z
    obtain ⟨h,c⟩ := mem_filter.mp z
    obtain ⟨s,k⟩ := mem_powersetCard.mp h
    obtain ⟨a,ay,az⟩ := exists_mem_notMem_of_card_lt_card (show Z.card < Y.card by omega)
    have eq : Z = Y.erase a := eq_of_subset_of_card_le
      (fun _ b => mem_erase.mpr ⟨fun e => az (e ▸ b),s b⟩)
      (by rw [card_erase_of_mem ay]; omega)
    exact ⟨a,mem_sdiff.mpr ⟨ay,fun q => az (sub Z z q)⟩,eq.symm⟩
  have eq : (∑ Z ∈ Y.powersetCard 4, edge X Z) = (F.card : ℤ) := by
    unfold edge F
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [eq]
  by_cases h : F.Nonempty
  · obtain ⟨Z,z⟩ := h
    have t := card_le_card (inter_subset_inter (Subset.refl X) (mem_powersetCard.mp
      (mem_filter.mp z).1).1)
    rw [(mem_filter.mp z).2] at t
    rw [card_sdiff_of_subset inter_subset_right,yc] at b
    omega
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  decide

lemma group_neighbor (xc : X.card = 4) (yc : Y.card = 5) (nx : X ∉ Y.powersetCard 4) :
    edges {X} (Y.powersetCard 4) ≤ 2 := by
  rw [edges,sum_singleton]
  exact group_neighbor_le xc yc nx

lemma patch_card (gc : ∀ X ∈ G, X.card = 5)
    (pd : (G : Set (Finset α)).PairwiseDisjoint (fun X => X.powersetCard 4)) :
    (patch G).card = 5*G.card := by
  rw [patch,card_biUnion pd]
  have eq : ∀ X ∈ G, (X.powersetCard 4).card = 5 := by
    intro X x
    rw [card_powersetCard,gc X x]
    decide
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

lemma group_inter (_gc : ∀ X ∈ G, X.card = 5)
    (pd : (G : Set (Finset α)).PairwiseDisjoint (fun X => X.powersetCard 4))
    (x : X ∈ G) (y : Y ∈ G) (ne : X ≠ Y) : (X ∩ Y).card ≤ 3 := by
  by_contra h
  obtain ⟨T,ht⟩ := exists_subset_card_eq (s := X ∩ Y) (n := 4) (by omega)
  exact disjoint_left.mp (pd x y ne) (mem_powersetCard.mpr ⟨ht.1.trans inter_subset_left,ht.2⟩)
    (mem_powersetCard.mpr ⟨ht.1.trans inter_subset_right,ht.2⟩)

lemma group_cross (xc : X.card = 5) (yc : Y.card = 5) (inter : (X ∩ Y).card ≤ 3) :
    edges (X.powersetCard 4) (Y.powersetCard 4) ≤ 4 := by
  let F := (X.powersetCard 4).filter (fun Z => (X ∩ Y) ⊆ Z)
  let C := (Y.powersetCard 4).filter (fun Z => (X ∩ Y) ⊆ Z)
  by_cases e : (X ∩ Y).card = 3
  · have fc : F.card ≤ 2 := by
      have b : F.card ≤ (X \ (X ∩ Y)).card := by
        apply card_le_card_of_surjOn X.erase
        intro Z z
        obtain ⟨h,c⟩ := mem_filter.mp z
        obtain ⟨s,k⟩ := mem_powersetCard.mp h
        obtain ⟨a,ax,az⟩ := exists_mem_notMem_of_card_lt_card (show Z.card < X.card by omega)
        have eq : Z = X.erase a := eq_of_subset_of_card_le
          (fun _ b => mem_erase.mpr ⟨fun e => az (e ▸ b),s b⟩)
          (by rw [card_erase_of_mem ax]; omega)
        exact ⟨a,mem_sdiff.mpr ⟨ax,fun q => az (c q)⟩,eq.symm⟩
      rw [card_sdiff_of_subset inter_subset_left,xc,e] at b
      exact b
    have cc : C.card ≤ 2 := by
      have b : C.card ≤ (Y \ (X ∩ Y)).card := by
        apply card_le_card_of_surjOn Y.erase
        intro Z z
        obtain ⟨h,c⟩ := mem_filter.mp z
        obtain ⟨s,k⟩ := mem_powersetCard.mp h
        obtain ⟨a,ay,az⟩ := exists_mem_notMem_of_card_lt_card (show Z.card < Y.card by omega)
        have eq : Z = Y.erase a := eq_of_subset_of_card_le
          (fun _ b => mem_erase.mpr ⟨fun e => az (e ▸ b),s b⟩)
          (by rw [card_erase_of_mem ay]; omega)
        exact ⟨a,mem_sdiff.mpr ⟨ay,fun q => az (c q)⟩,eq.symm⟩
      rw [card_sdiff_of_subset inter_subset_right,yc,e] at b
      exact b
    have eq : edges (X.powersetCard 4) (Y.powersetCard 4) = edges F C := by
      unfold edges
      rw [sum_filter]
      apply sum_congr rfl
      intro P hp
      have ps := (mem_powersetCard.mp hp).1
      by_cases v : X ∩ Y ⊆ P
      · rw [ite_eq_left v,sum_filter]
        apply sum_congr rfl
        intro Q hq
        by_cases w : X ∩ Y ⊆ Q
        · rw [ite_eq_left w]
        have ne : (P ∩ Q).card ≠ 3 := fun z =>
          w ((eq_of_subset_of_card_le (inter_subset_inter ps (mem_powersetCard.mp hq).1)
            (by omega)).symm ▸ inter_subset_right)
        simp [edge,ne,w]
      rw [ite_eq_right v]
      apply sum_eq_zero
      intro Q hq
      have ne : (P ∩ Q).card ≠ 3 := fun z =>
        v ((eq_of_subset_of_card_le (inter_subset_inter ps (mem_powersetCard.mp hq).1)
          (by omega)).symm ▸ inter_subset_left)
      simp [edge,ne]
    rw [eq,edges]
    have b : (∑ P ∈ F, ∑ Q ∈ C, edge P Q) ≤ ∑ _P ∈ F, ∑ _Q ∈ C, (1:ℤ) :=
      sum_le_sum fun P _ => sum_le_sum fun Q _ => edge_le P Q
    simp only [sum_const,nsmul_eq_mul,mul_one] at b
    exact b.trans (by
      have r : (C.card : ℤ) ≤ 2 := by omega
      have s : (F.card : ℤ) ≤ 2 := by omega
      simpa using mul_le_mul s r (Int.natCast_nonneg _) (by decide))
  unfold edges
  have eq : ∀ P ∈ X.powersetCard 4, ∀ Q ∈ Y.powersetCard 4, edge P Q = 0 := by
    intro P p Q q
    have s := card_le_card (inter_subset_inter (mem_powersetCard.mp p).1 (mem_powersetCard.mp q).1)
    have ne : (P ∩ Q).card ≠ 3 := by omega
    simp [edge,ne]
  simp [sum_eq_zero (fun P p => sum_eq_zero (eq P p))]

end Route


namespace Route
open Finset GlobalCounting LocalCost
open scoped Classical
variable {α : Type*} [DecidableEq α] {S U X Y T D M : Finset α}
  {B A G : Finset (Finset α)}

lemma edges_union (A C F : Finset (Finset α)) (h : Disjoint A C) :
    edges (A ∪ C) F = edges A F + edges C F := by rw [edges, sum_union h]; rfl

lemma edges_diag (X : Finset α) (xc : X.card = 5) :
    edges (X.powersetCard 4) (X.powersetCard 4) ≤ 20 := by
  let F := X.powersetCard 4
  have c : F.card = 5 := by rw [show F = X.powersetCard 4 from rfl,card_powersetCard,xc]; decide
  have b : ∀ P ∈ F, ∑ Q ∈ F, edge P Q ≤ 4 := by
    intro P p
    have e : edge P P = 0 := by simp [edge,(mem_powersetCard.mp p).2]
    rw [← sum_erase_add F (edge P) p,e,add_zero]
    have t := sum_le_sum (s := F.erase P) (f := edge P) (g := fun _ => (1:ℤ))
      (fun Q _ => edge_le P Q)
    rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem p,c] at t
    exact t
  unfold edges
  change (∑ P ∈ F, ∑ Q ∈ F, edge P Q) ≤ 20
  have z := sum_le_sum b
  rw [sum_const,nsmul_eq_mul,c] at z
  exact z

set_option maxHeartbeats 1000000 in
theorem group_edges (sz : ∀ X ∈ A, X.card = 4) (gc : ∀ X ∈ G, X.card = 5)
    (pd : (G : Set (Finset α)).PairwiseDisjoint (fun X => X.powersetCard 4))
    (sub : patch G ⊆ A) (v : ℤ) (h : edges (A \ patch G) (A \ patch G) ≤ v) :
    edges A A ≤ v + 4*(G.card : ℤ)*A.card - 16*(G.card : ℤ)*((G.card : ℤ)-1) := by
  let P := patch G
  let R := A \ P
  have sep : Disjoint R P := sdiff_disjoint
  have e : R ∪ P = A := sdiff_union_of_subset sub
  have pc : P.card = 5*G.card := patch_card gc pd
  have rc : R.card + P.card = A.card := card_sdiff_add_card_eq_card sub
  have cross : edges R P ≤ 2*(R.card : ℤ)*G.card := by
    unfold edges
    change (∑ X ∈ R, ∑ Y ∈ patch G, edge X Y) ≤ _
    simp only [patch,sum_biUnion pd]
    have b : (∑ X ∈ R, ∑ K ∈ G, ∑ Y ∈ K.powersetCard 4, edge X Y) ≤
        ∑ _X ∈ R, ∑ _K ∈ G, (2:ℤ) := by
      apply sum_le_sum
      intro X x
      apply sum_le_sum
      intro K k
      exact group_neighbor_le (sz X (mem_sdiff.mp x).1) (gc K k)
        (fun u => (mem_sdiff.mp x).2 (mem_biUnion.mpr ⟨K,k,u⟩))
    rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at b
    exact b.trans (le_of_eq (by ac_rfl))
  have self : edges P P ≤ (G.card : ℤ)*(20+4*((G.card : ℤ)-1)) := by
    unfold edges
    change (∑ X ∈ patch G, ∑ Y ∈ patch G, edge X Y) ≤ _
    simp only [patch,sum_biUnion pd]
    have eq : (∑ K ∈ G, ∑ X ∈ K.powersetCard 4, ∑ J ∈ G, ∑ Y ∈ J.powersetCard 4, edge X Y) =
        ∑ K ∈ G, ∑ J ∈ G, edges (K.powersetCard 4) (J.powersetCard 4) := by
      apply sum_congr rfl
      intro K _
      rw [sum_comm]
      rfl
    rw [eq]
    have b : ∀ K ∈ G, ∑ J ∈ G, edges (K.powersetCard 4) (J.powersetCard 4) ≤
        20+4*((G.card : ℤ)-1) := by
      intro K k
      rw [← sum_erase_add G (fun J => edges (K.powersetCard 4) (J.powersetCard 4)) k]
      have stay := edges_diag K (gc K k)
      have t := sum_le_sum (s := G.erase K)
        (f := fun J => edges (K.powersetCard 4) (J.powersetCard 4)) (g := fun _ => (4:ℤ))
        (fun J j => group_cross (gc K k) (gc J (mem_erase.mp j).2)
          (group_inter gc pd k (mem_erase.mp j).2 (Ne.symm (mem_erase.mp j).1)))
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem k] at t
      have pos := card_pos.mpr ⟨K,k⟩
      omega
    have t := sum_le_sum b
    rw [sum_const,nsmul_eq_mul] at t
    exact t
  have decomp : edges A A = edges R R + edges R P + (edges R P + edges P P) := by
    rw [← e,edges_union R P _ sep,edge_symm R (R ∪ P),edges_union R P R sep,
      edge_symm P R,edge_symm P (R ∪ P),edges_union R P P sep]
  rw [decomp]
  have m : (R.card : ℤ) = A.card - 5*(G.card : ℤ) := by omega
  change edges R R ≤ v at h
  rw [m] at cross
  simp only [mul_sub,sub_mul,mul_add,mul_one,mul_assoc] at cross self ⊢
  have p : (A.card : ℤ) * G.card = (G.card : ℤ) * A.card := mul_comm _ _
  rw [p] at cross
  have q : (G.card : ℤ) * (20:ℤ) = 20 * (G.card : ℤ) := mul_comm _ _
  rw [q] at self
  have r : (G.card : ℤ) * (4 * (G.card : ℤ)) = 4 * ((G.card : ℤ) * G.card) := by ac_rfl
  rw [r] at self
  have h4 : (G.card : ℤ) * 4 = 4*(G.card : ℤ) := mul_comm _ _
  rw [h4] at self
  have z : (2:ℤ) * (5*((G.card : ℤ) * G.card)) = 10*((G.card : ℤ)*G.card) := by
    rw [← mul_assoc]
    rfl
  rw [z] at cross
  omega

lemma group_cover (g : ∀ X ∈ G, X.card = 5)
    (pd : (G : Set (Finset α)).PairwiseDisjoint (fun X => X.powersetCard 4))
    (sub : patch G ⊆ A) (tc : T.card = 3) :
    5*G.card ≤ A.card ∧
    (A.filter (T ⊆ ·)).card + 3*G.card ≤ A.card := by
  have p := patch_card g pd
  have c := card_le_card sub
  have d : (patch G).filter (fun X => ¬ T ⊆ X) ⊆ A.filter (fun X => ¬ T ⊆ X) :=
    filter_subset_filter _ sub
  have e : (∑ X ∈ G, ((X.powersetCard 4).filter (fun Y => ¬ T ⊆ Y)).card) =
      ((patch G).filter (fun X => ¬ T ⊆ X)).card := by
    simp only [card_eq_sum_ones, sum_filter,patch,sum_biUnion pd]
  have t : ∀ X ∈ G, 3 ≤ ((X.powersetCard 4).filter (fun Y => ¬ T ⊆ Y)).card := by
    intro X x
    have c := g X x
    have p := card_filter_add_card_filter_not (s := X.powersetCard 4) (fun Y => T ⊆ Y)
    rw [card_powersetCard,c,show (5:ℕ).choose 4 = 5 by decide] at p
    have k : ((X.powersetCard 4).filter (T ⊆ ·)).card ≤ 2 := by
      by_cases sub : T ⊆ X
      · have b : ((X.powersetCard 4).filter (T ⊆ ·)).card ≤ (X \ T).card := by
          apply card_le_card_of_surjOn X.erase
          intro Z z
          obtain ⟨h,q⟩ := mem_filter.mp z
          obtain ⟨s,k⟩ := mem_powersetCard.mp h
          obtain ⟨a,ax,az⟩ := exists_mem_notMem_of_card_lt_card (show Z.card < X.card by omega)
          have eq : Z = X.erase a := eq_of_subset_of_card_le
            (fun _ b => mem_erase.mpr ⟨fun e => az (e ▸ b),s b⟩)
            (by rw [card_erase_of_mem ax]; omega)
          exact ⟨a,mem_sdiff.mpr ⟨ax,fun v => az (q v)⟩,eq.symm⟩
        rw [card_sdiff_of_subset sub,c,tc] at b
        exact b
      have eq : (X.powersetCard 4).filter (T ⊆ ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro Z z
        exact sub ((mem_filter.mp z).2.trans (mem_powersetCard.mp (mem_filter.mp z).1).1)
      rw [eq,card_empty]
      decide
    omega
  have k := sum_le_sum t
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,e] at k
  have q := card_le_card d
  have eq := card_filter_add_card_filter_not (s := A) (fun X => T ⊆ X)
  omega

end Route


namespace Route
open Finset GlobalCounting LocalCost
open scoped Classical
variable {α : Type*} [DecidableEq α] {S U X Y T D M : Finset α}
  {B A G : Finset (Finset α)}

def projected (B : Finset (Finset α)) (U : Finset α) := (through B U).image (· \ U)

lemma groups_disjoint (S : Finset α) (B : Finset (Finset α)) (U : Finset α) :
    (groups S B U : Set (Finset α)).PairwiseDisjoint (fun X => X.powersetCard 4) := by
  intro X x Y y ne
  exact disjoint_left.mpr fun _ p q => ne
    ((mem_filter.mp x).2.exclusion (mem_filter.mp y).2 p q)

lemma groups_fit (S : Finset α) (B : Finset (Finset α)) (U : Finset α) :
    patch (groups S B U) ⊆ projected B U := by
  intro T t
  obtain ⟨X,x,p⟩ := mem_biUnion.mp t
  have a := (mem_filter.mp x).2
  refine mem_image.mpr ⟨U ∪ T,mem_filter.mpr ⟨a.shape.2.2 T p,subset_union_left⟩,?_⟩
  exact union_sdiff_cancel_left (Disjoint.mono_right (mem_powersetCard.mp p).1 a.shape.2.1.symm)

lemma groups_size (S : Finset α) (B : Finset (Finset α)) (U : Finset α) :
    ∀ X ∈ groups S B U, X.card = 5 := fun _X x =>
      (mem_powersetCard.mp (mem_filter.mp x).1).2

lemma group_member_no_mark (_l : Link S B U) (p : X ∈ patch (groups S B U))
    (x : α) (hx : x ∈ X) : 4 ≤ degree B (insert x U) := by
  obtain ⟨Y,y,h⟩ := mem_biUnion.mp p
  have yt := (mem_powersetCard.mp h).1 hx
  have a := (mem_filter.mp y).2
  let R := (Y.erase x).powersetCard 3
  have c : R.card = 4 := by
    unfold R
    rw [card_powersetCard,card_erase_of_mem yt,groups_size S B U Y y]
    decide
  have info : ∀ M ∈ R, insert x M ∈ Y.powersetCard 4 ∧ x ∉ M := by
    intro M m
    obtain ⟨s,k⟩ := mem_powersetCard.mp m
    have nx : x ∉ M := fun t => notMem_erase x Y (s t)
    exact ⟨mem_powersetCard.mpr ⟨insert_subset yt (s.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem nx,k]⟩,nx⟩
  have v : R.card ≤ (through B (insert x U)).card := by
    refine card_le_card_of_injOn (fun M => U ∪ insert x M) ?_ ?_
    · intro M m
      exact mem_filter.mpr ⟨a.shape.2.2 _ (info M m).1,
        insert_subset (mem_union_right _ (mem_insert_self _ _)) subset_union_left⟩
    intro M m N n eq
    have p := Disjoint.mono_right (mem_powersetCard.mp (info M m).1).1 a.shape.2.1.symm
    have q := Disjoint.mono_right (mem_powersetCard.mp (info N n).1).1 a.shape.2.1.symm
    have e := congrArg (fun T => T \ U) eq
    change (U ∪ insert x M) \ U = (U ∪ insert x N) \ U at e
    rw [union_sdiff_cancel_left p,union_sdiff_cancel_left q] at e
    have k := congrArg (fun T : Finset α => T.erase x) e
    simpa only [erase_insert (info M m).2,erase_insert (info N n).2] using k
  rw [← th_card]
  omega

theorem group_marks_disjoint (l : Link S B U) :
    Disjoint (patch (groups S B U)) ((projected B U).filter
      (fun X => ∃ x ∈ X, insert x U ∈ smallSet B (marks S B U))) := by
  apply disjoint_left.mpr
  intro X p k
  obtain ⟨_,x,hx,m⟩ := mem_filter.mp k
  have b := group_member_no_mark l p x hx
  have v := (mem_filter.mp m).2
  rw [w] at v
  omega

end Route


namespace Route
open Finset GlobalCounting LocalCost
open scoped Classical
variable {α : Type*} [DecidableEq α] {S U T : Finset α}
  {B : Finset (Finset α)}

theorem group_cut (_l : Link S B U) (F : Finset (Finset α))
    (fsub : F ⊆ projected B U)
    (pd : Disjoint (patch (groups S B U)) F)
    (td : Disjoint ((projected B U).filter (T ⊆ ·)) F)
    (tc : T.card = 3) :
    ((projected B U).filter (T ⊆ ·)).card + 3*(groups S B U).card + F.card ≤
      (projected B U).card := by
  let A := projected B U
  have sub : patch (groups S B U) ⊆ A \ F := by
    intro X x
    exact mem_sdiff.mpr ⟨groups_fit S B U x,fun y => disjoint_left.mp pd x y⟩
  have b := (group_cover (groups_size S B U) (groups_disjoint S B U) sub tc).2
  have eq : (A \ F).filter (T ⊆ ·) = A.filter (T ⊆ ·) := by
    ext X
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,fun h =>
      disjoint_left.mp td (mem_filter.mpr p) h⟩,p.2⟩⟩
  rw [eq] at b
  change ((projected B U).filter (T ⊆ ·)).card + 3*(groups S B U).card ≤ (projected B U \ F).card at b
  have c := card_sdiff_add_card_eq_card fsub
  omega

end Route


namespace Route
open Finset GlobalCounting LocalCost
open scoped Classical
variable {α : Type*} [DecidableEq α] {S U T : Finset α}
  {B : Finset (Finset α)}

lemma freq_disjoint (sz : ∀ X ∈ projected B U, X.card = 4)
    (F : Finset (Finset α)) (fs : F ⊆ projected B U)
    (nb : ∀ X ∈ F, ∑ Y ∈ projected B U, edge X Y ≤ 1)
    (tc : T.card = 3) (big : 3 ≤ ((projected B U).filter (T ⊆ ·)).card) :
    Disjoint ((projected B U).filter (T ⊆ ·)) F := by
  apply disjoint_left.mpr
  intro X x y
  let R := ((projected B U).filter (T ⊆ ·)).erase X
  have eq : ∀ Y ∈ R, edge X Y = 1 := by
    intro Y z
    have ne := (mem_erase.mp z).1
    have b := mem_filter.mp (mem_erase.mp z).2
    have c := sz X (fs y)
    have d := sz Y b.1
    have sub : T ⊆ X ∩ Y := subset_inter (mem_filter.mp x).2 b.2
    have s := card_le_card sub
    have hi : (X ∩ Y).card < 4 := by
      by_contra h
      exact ne ((eq_of_subset_of_card_le (show X ∩ Y ⊆ Y from inter_subset_right) (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_left (by omega)))
    simp [edge,show (X ∩ Y).card = 3 by omega]
  have b := sum_le_sum_of_subset_of_nonneg (f := edge X)
    (show R ⊆ projected B U from (erase_subset _ _).trans (filter_subset _ _))
    (fun Y _ _ => edge_nn X Y)
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_one] at b
  have c := nb X y
  have z : R.card = ((projected B U).filter (T ⊆ ·)).card - 1 := card_erase_of_mem x
  omega

end Route


namespace Route
open Finset GlobalCounting LocalCost
variable {α : Type*} [DecidableEq α] {S U : Finset α} {B : Finset (Finset α)}

lemma group_edge_bound (sz : ∀ X ∈ projected B U, X.card = 4)
    (v : ℤ) (h : edges (projected B U \ patch (groups S B U))
      (projected B U \ patch (groups S B U)) ≤ v) :
    edges (projected B U) (projected B U) ≤
      v + 4*((groups S B U).card : ℤ)*(projected B U).card -
      16*((groups S B U).card : ℤ)*(((groups S B U).card : ℤ)-1) :=
  group_edges sz (groups_size S B U) (groups_disjoint S B U) (groups_fit S B U) v h

lemma group_rest_card (S : Finset α) (B : Finset (Finset α)) (U : Finset α) :
    (projected B U \ patch (groups S B U)).card =
      (projected B U).card - 5*(groups S B U).card := by
  rw [card_sdiff_of_subset (groups_fit S B U),patch_card (groups_size S B U) (groups_disjoint S B U)]

end Route

/- Sum the local bounds and the transfers over all five-sets. -/
namespace Assembly2213.Final
open Finset GlobalCounting
variable {α : Type*} [DecidableEq α]

/-- Exceptional sending cost is covered by the exact routed debit. Old and
    eight-set credits do not reduce the low-degree physical cost. -/
theorem localPaid (S : Finset α) (B : Finset (Finset α)) (m : Route.Model S B)
    (ordinaryPay : ∀ U ∈ S.powersetCard 5, Route.ordinary S B U →
      Route.bill S B U ≤ LocalCost.balance S B U) :
    0 ≤ ∑ U ∈ S.powersetCard 5, LocalCost.balance S B U := by
  classical
  have point (U : Finset α) (hu : U ∈ S.powersetCard 5) :
      Route.bill S B U ≤ LocalCost.balance S B U + Route.debt S B U := by
    have L := m.lk hu
    by_cases h : Route.ordinary S B U
    · rw [Route.ordinary_debt L h, add_zero]
      exact ordinaryPay U hu h
    · have e := Route.exceptional L h
      have hg : g B U ≤ 30 := by rcases e.1 with h|h <;> omega
      have c := LocalCost.credit_early L hg
      rw [e.2.1]
      omega
  have hs := sum_le_sum point
  rw [sum_add_distrib] at hs
  have hRoute := Route.balance m
  omega

/-- Ordinary g=0 requires no transfer and has nonnegative cost. -/
theorem ordinary_zero (S : Finset α) (B : Finset (Finset α))
    (U : Finset α) (L : LocalCost.Link S B U) (h : g B U=0) :
    Route.bill S B U ≤ LocalCost.balance S B U := by
  have labels := Route.labels L
  have marks : Route.marks S B U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    have a := labels.allowed T ht
    have b := LocalCost.sum_cap L (labels.sub ht)
    rcases a with a|a|a|a <;> omega
  have groups : (Route.groups S B U).card = 0 := by have s:=labels.spent; omega
  unfold Route.bill
  rw [marks,sum_empty,groups,Nat.cast_zero,mul_zero,zero_add]
  have c := (LocalCost.low_degree L (by omega)).1
  have r := LocalCost.credit_early L (by omega)
  rcases c with c|c
  · omega
  · omega

/-- Checked small ordinary ranges g=1..6. -/
theorem ordinary_small (S : Finset α) (B : Finset (Finset α))
    (U : Finset α) (L : LocalCost.Link S B U) (o : Route.ordinary S B U)
    (lo : 1≤g B U) (hi : g B U≤6) :
    Route.bill S B U ≤ LocalCost.balance S B U := by
  exact LocalCost.small_complete L (Route.labels L)
    (fun T _ hw h => Route.unpaired_fee (S:=S) (B:=B) (U:=U) hw h)
    lo hi (fun e T ht => by have c:=(Route.ordinary_caps L o T ht).1 e; omega)
    (fun e T ht => by have c:=(Route.ordinary_caps L o T ht).2 e; omega)

/-- Checked ordinary fill ranges: 7..16 with a large mark, or
    small-only g≤10 excluding the unmarked case at 10. -/
theorem ordinary_fill (S : Finset α) (B : Finset (Finset α))
    (U : Finset α) (L : LocalCost.Link S B U)
    (lo : 7≤g B U) (hi : g B U≤16)
    (elig : (∀ T ∈ Route.marks S B U,w B T=1∨w B T=2) →
      g B U≤10 ∧ (g B U=10→ (Route.marks S B U).Nonempty)) :
    Route.bill S B U ≤ LocalCost.balance S B U := by
  have hh := LocalCost.ordinary_fill L (Route.labels L) lo hi elig
  unfold Route.bill
  omega

/-- Separate the ordinary cases still needed after the low ranges.
    This reduction keeps the remaining inequality as an explicit premise.
    The proof of all_local_paid discharges it below. -/
theorem from_remaining_cases (S : Finset α) (B : Finset (Finset α))
    (m : Route.Model S B)
    (remaining : ∀ U ∈ S.powersetCard 5, Route.ordinary S B U →
      7≤g B U →
      (g B U≤16 → ¬ ((∀ T∈Route.marks S B U,w B T=1∨w B T=2) →
        g B U≤10 ∧ (g B U=10→(Route.marks S B U).Nonempty))) →
      Route.bill S B U ≤ LocalCost.balance S B U) :
    0≤∑ U∈S.powersetCard 5,LocalCost.balance S B U := by
  classical
  apply localPaid S B m
  intro U hu o
  have L := m.lk hu
  have gn := LocalCost.g_nonneg L
  by_cases h0 : g B U=0
  · exact ordinary_zero S B U L h0
  by_cases small : g B U≤6
  · exact ordinary_small S B U L o (by omega) small
  by_cases fill : g B U≤16 ∧ ((∀ T∈Route.marks S B U,w B T=1∨w B T=2) →
      g B U≤10 ∧ (g B U=10→(Route.marks S B U).Nonempty))
  · exact ordinary_fill S B U L (by omega) fill.1 fill.2
  exact remaining U hu o (by omega) (fun hh he => fill ⟨hh,he⟩)


/-- The physical small-mark partner classes for the residual four-set link. -/
theorem physical_small_marks (S : Finset α) (B M : Finset (Finset α)) (U : Finset α)
    {u : ℤ} {f : Finset α → ℤ} (L : LocalCost.Link S B U) (m : LocalCost.Labels S B M U u f) :
    Walks.SmallMarks (S \ U) (LocalCost.res B U) (LocalCost.support S B M U) := by
  obtain ⟨sub,cu⟩ := mem_powersetCard.mp L.face
  refine ⟨filter_subset _ _, fun X hx => (LocalCost.res_fit L X hx).1,
    fun X hx => (LocalCost.res_fit L X hx).2, ?_, LocalCost.res_partners L m⟩
  rw [card_sdiff_of_subset sub,L.ground,cu]


theorem physical_small_avoid (S : Finset α) (B M : Finset (Finset α)) (U : Finset α)
    {u : ℤ} {f : Finset α → ℤ} (L : LocalCost.Link S B U) (m : LocalCost.Labels S B M U u f) :
    LocalCost.SmallAvoid S B M U := by
  unfold LocalCost.SmallAvoid
  intro x hx
  exact Walks.avoidance (physical_small_marks S B M U L m) hx

theorem ordinary_high (S : Finset α) (B : Finset (Finset α))
    (U : Finset α) (L : LocalCost.Link S B U) (lo : 62≤g B U) :
    Route.bill S B U ≤ LocalCost.balance S B U := by
  have m := Route.labels L
  exact LocalCost.high_complete L m (physical_small_avoid S B (Route.marks S B U) U L m) lo

theorem all_except_middle (S : Finset α) (B : Finset (Finset α)) (m : Route.Model S B)
    (middlePay : ∀ U ∈ S.powersetCard 5, Route.ordinary S B U →
      7≤g B U → g B U≤61 →
      (g B U≤16 → ¬ ((∀ T∈Route.marks S B U,w B T=1∨w B T=2) →
        g B U≤10 ∧ (g B U=10→(Route.marks S B U).Nonempty))) →
      Route.bill S B U ≤ LocalCost.balance S B U) :
    0≤∑ U∈S.powersetCard 5,LocalCost.balance S B U := by
  apply from_remaining_cases S B m
  intro U hu o lo h
  by_cases hi : 62≤g B U
  · exact ordinary_high S B U (m.lk hu) hi
  exact middlePay U hu o lo (by omega) h


theorem residual_cover (S : Finset α) (B : Finset (Finset α)) (U : Finset α)
    (L : LocalCost.Link S B U) :
    ∀ x ∈ S \ U, ∃ X ∈ LocalCost.res B U, x ∈ X := by
  intro x hx
  obtain ⟨xs,xu⟩ := mem_sdiff.mp hx
  obtain ⟨us,cu⟩ := mem_powersetCard.mp L.face
  have hT : insert x U ∈ S.powersetCard 6 :=
    mem_powersetCard.mpr ⟨insert_subset xs us, by rw [card_insert_of_notMem xu,cu]⟩
  obtain ⟨C,hC,sub⟩ := L.cover _ hT
  have uC : U ⊆ C := Finset.Subset.trans (subset_insert x U) sub
  refine ⟨C\U,mem_image.mpr ⟨C,mem_filter.mpr ⟨hC,uC⟩,rfl⟩,?_⟩
  exact mem_sdiff.mpr ⟨sub (mem_insert_self _ _),xu⟩

/-- The geometric and arithmetic arguments use equal entries at every index.
    Both copies use the same order of the twelve-bit cells. -/
theorem tableR (d t : ℕ) : Walks.R d t = LocalCost.R d t := rfl
theorem tableStar (d : ℕ) : Walks.star d = LocalCost.star d := rfl
theorem projected_eq (B : Finset (Finset α)) (U : Finset α) :
    Route.projected B U = LocalCost.res B U := rfl

/-- Choose t=max(12,actual maximal triple multiplicity), and prove each
    geometric input of the no-small-mark arithmetic from the actual residual
    family and its actual routed groups. -/
theorem physical_unmarked (S : Finset α) (B : Finset (Finset α)) (U : Finset α)
    (L : LocalCost.Link S B U) (x : ℕ) (hg : g B U = x)
    (lo : 10≤x) (hi : x≤61) :
    ∃ t : ℕ, LocalCost.Unmarked S B U x t (Route.groups S B U).card := by
  classical
  let A := LocalCost.res B U
  let Q := S \ U
  let G := Route.groups S B U
  let u := G.card
  have fit : ∀ X∈A, X⊆Q := fun X hx => (LocalCost.res_fit L X hx).1
  have sz : ∀ X∈A, X.card=4 := fun X hx => (LocalCost.res_fit L X hx).2
  have ground : Q.card=20 := by
    obtain ⟨us,cu⟩ := mem_powersetCard.mp L.face
    unfold Q
    rw [card_sdiff_of_subset us,L.ground,cu]
  have cov : ∀ a∈Q, ∃ X∈A, a∈X := residual_cover S B U L
  have d : A.card=x+5 := by
    have r := LocalCost.res_card B U
    change (A.card : ℤ) = degree B U at r
    unfold g at hg
    omega
  have dcap : A.card≤66 := by omega
  have q3 : (Q.powersetCard 3).Nonempty := by
    apply card_pos.mp
    rw [card_powersetCard,ground]
    decide
  let freq (T : Finset α) := (A.filter (T⊆·)).card
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image (Q.powersetCard 3) freq q3
  let r := freq T
  let t := max 12 r
  have rle : r≤17 := by
    have sub : A.filter (T⊆·) ⊆ (Q.powersetCard 4).filter (T⊆·) := by
      intro X hx
      obtain ⟨ha,ht⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fit X ha,sz X ha⟩,ht⟩
    have c := card_le_card sub
    have st := (mem_powersetCard.mp hT).1
    have ct := (mem_powersetCard.mp hT).2
    rw [card_filter_powersetCard_subset T Q 4 st (by omega),ground,ct] at c
    change r ≤ Nat.choose (20-3) (4-3) at c
    exact c.trans_eq (by decide)
  have rd : r≤A.card := card_filter_le _ _
  have mt : 12≤t := le_max_left _ _
  have rt : r≤t := le_max_right _ _
  have tt : t≤17 := max_le (by decide) rle
  have td : t≤x+5 := max_le (by omega) (by omega)
  have actual (h : 12<t) : r=t := by unfold t at h ⊢; omega
  have witness : 12<t → ∃ D∈LocalCost.extLevel S U 8, degree B D=t := by
    intro h
    have st := (mem_powersetCard.mp hT).1
    have e := LocalCost.res_degree B st
    change (r:ℤ)=degree B (U∪T) at e
    exact ⟨U∪T,LocalCost.res_ext L hT,by rw [← e,actual h]⟩
  have notall : t=x+5 → 17≤t := by
    intro eq
    have hrt : r=t := actual (by omega)
    have all : A.filter (T⊆·)=A :=
      eq_of_subset_of_card_le (filter_subset _ _) (by change A.card≤r; omega)
    have rest : A.filter (fun X=>¬T⊆X)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      have a := mem_filter.mp hx
      have b : X∈A.filter (T⊆·) := all.symm ▸ a.1
      exact a.2 (mem_filter.mp b).2
    have unseen := Walks.unseen ground fit sz cov hT
    change (Q \ (T ∪ (A.filter (T⊆·)).biUnion (· \ T))).card = 17-r ∧
      Q \ (T ∪ (A.filter (T⊆·)).biUnion (· \ T)) ⊆
        (A.filter (fun X=>¬T⊆X)).biUnion (· \ T) at unseen
    rw [rest,biUnion_empty] at unseen
    have e := subset_empty.mp unseen.2
    rw [e,card_empty] at unseen
    have h := unseen.1
    omega
  have gc : ∀ X∈G,X.card=5 := Route.groups_size S B U
  have pd : (G : Set (Finset α)).PairwiseDisjoint (fun X=>X.powersetCard 4) :=
    Route.groups_disjoint S B U
  have patchsub : Route.patch G ⊆ A := Route.groups_fit S B U
  have triple : 12<t → t+3*u≤x+5 := by
    intro h
    have c := Route.group_cut L (T:=T) (∅ : Finset (Finset α))
      (empty_subset _) (disjoint_empty_right _) (disjoint_empty_right _)
      (mem_powersetCard.mp hT).2
    change r+3*u+0≤A.card at c
    rw [actual h,d] at c
    omega
  have nstar := Walks.star_bound Q A fit sz dcap ground
  have nr := Walks.bound Q A t fit sz dcap tt (fun V hv => (hmax V hv).trans rt)
  rw [tableStar,d,LocalCost.res_pairs L 3] at nstar
  rw [tableR,d,LocalCost.res_pairs L 3] at nr
  let E := A \ Route.patch G
  have Ecard : E.card=x+5-5*u := by
    unfold E
    rw [card_sdiff_of_subset patchsub,Route.patch_card gc pd,d]
  have Efit : ∀ X∈E,X⊆Q := fun X hx=>fit X (mem_sdiff.mp hx).1
  have Esz : ∀ X∈E,X.card=4 := fun X hx=>sz X (mem_sdiff.mp hx).1
  have Estar := Walks.star_bound Q E Efit Esz (by omega) ground
  rw [tableStar,Ecard] at Estar
  have eg := Route.group_edges sz gc pd patchsub _ Estar
  change (∑ X∈A,∑ Y∈A, if (X∩Y).card=3 then (1:ℤ) else 0) ≤
    (LocalCost.star (x+5-5*u):ℤ)+4*(u:ℤ)*A.card-16*(u:ℤ)*((u:ℤ)-1) at eg
  rw [LocalCost.res_pairs L 3,d] at eg
  have edges : LocalCost.n B U 3 ≤ LocalCost.edgeCap (x+5) t u := by
    exact le_min (le_min nstar nr) eg
  have weak : ((∑ X∈A,∑ Y∈A, Walks.bad X Y : ℕ):ℤ)=LocalCost.N B U :=
    LocalCost.res_bad L
  have fourteen : x=10 → t=14 → 28≤LocalCost.N B U := by
    intro hx ht
    have hrt := actual (by omega)
    have freq14 : (A.filter (T⊆·)).card=14 := by change r=14; omega
    have d15 : A.card=15 := by omega
    have b := Walks.fourteen_bad ground fit sz cov d15 hT freq14
    omega
  have shallow : x=10 → (t=12∨t=13) →
      18≤LocalCost.N B U ∨ LocalCost.n B U 3≤if t=12 then 140 else 156 := by
    intro hx ht
    have d15 : A.card=15 := by omega
    rcases ht with h12|h13
    · rw [h12,ite_eq_left rfl]
      by_cases hr : r≤11
      · right
        have b := Walks.bound Q A 11 fit sz dcap (by decide)
          (fun V hv => (hmax V hv).trans hr)
        rw [d15,LocalCost.res_pairs L 3,show Walks.R 15 11=138 by decide] at b
        omega
      · have freq12 : (A.filter (T⊆·)).card=12 := by change r=12; omega
        rcases Walks.twelve_edges ground fit sz cov d15 hT freq12 with b|b
        · left
          omega
        · right
          rwa [LocalCost.res_pairs L 3] at b
    · rw [h13,ite_eq_right (by decide : ¬(13:ℕ)=12)]
      have freq13 : (A.filter (T⊆·)).card=13 := by change r=13; have := actual (by omega); omega
      rcases Walks.thirteen_edges ground fit sz cov d15 hT freq13 with b|b
      · left
        omega
      · right
        rwa [LocalCost.res_pairs L 3] at b
  exact ⟨t,⟨⟨witness⟩,mt,tt,td,notall,triple,edges,fourteen,shallow⟩⟩


theorem ordinary_noSmall (S : Finset α) (B : Finset (Finset α))
    (U : Finset α) (L : LocalCost.Link S B U) (lo : 10≤g B U) (hi : g B U≤61)
    (only : ∀ T∈Route.marks S B U, 32≤g B U ∧ (w B T=4∨w B T=6)) :
    Route.bill S B U ≤ LocalCost.balance S B U := by
  let x := (g B U).toNat
  have hg : g B U = (x:ℤ) := (Int.toNat_of_nonneg (by omega : 0≤g B U)).symm
  have lox : 10≤x := by omega
  have hix : x≤61 := by omega
  obtain ⟨t,r⟩ := physical_unmarked S B U L x hg lox hix
  exact LocalCost.noSmall_complete L (Route.labels L) hg lox hix r
    (fun T ht => ⟨by have hh := (only T ht).1; omega,(only T ht).2⟩)


theorem all_except_middle_marked (S : Finset α) (B : Finset (Finset α)) (m : Route.Model S B)
    (middlePay : ∀ U∈S.powersetCard 5,Route.ordinary S B U →
      11≤g B U → g B U≤61 →
      (g B U≤16 → ¬ ((∀ T∈Route.marks S B U,w B T=1∨w B T=2) →
        g B U≤10 ∧ (g B U=10→(Route.marks S B U).Nonempty))) →
      (¬ ∀ T∈Route.marks S B U,32≤g B U ∧ (w B T=4∨w B T=6)) →
      Route.bill S B U ≤ LocalCost.balance S B U) :
    0≤∑ U∈S.powersetCard 5, LocalCost.balance S B U := by
  classical
  apply all_except_middle S B m
  intro U hu o lo hi fill
  have ge10 : 10≤g B U := by
    by_contra hn
    exact fill (by omega) (fun _ => ⟨by omega,fun h=>False.elim (by omega)⟩)
  by_cases only : ∀ T∈Route.marks S B U,32≤g B U ∧ (w B T=4∨w B T=6)
  · exact ordinary_noSmall S B U (m.lk hu) ge10 hi only
  have ge11 : 11≤g B U := by
    by_contra hn
    have eq : g B U=10 := by omega
    have ne : (Route.marks S B U).Nonempty := by
      by_contra e
      have z := not_nonempty_iff_eq_empty.mp e
      exact only (fun T ht => False.elim (by rw [z] at ht; exact notMem_empty T ht))
    exact fill (by omega) (fun _=>⟨by omega,fun _=>ne⟩)
  exact middlePay U hu o ge11 hi fill only

end Assembly2213.Final










/- If at least one small mark occurs, translate the bound on ordered edges
   in the four-set family back to the original link. -/
set_option autoImplicit false
namespace SmallBridge
open Finset GlobalCounting LocalCost
variable {α : Type*} [DecidableEq α]
variable {S U : Finset α} {B : Finset (Finset α)}

theorem marksModel (L : Link S B U) :
    Walks.SmallMarks (S \ U) (res B U) (support S B (Route.marks S B U) U) := by
  refine ⟨filter_subset _ _,fun X hx => (res_fit L X hx).1,
    fun X hx => (res_fit L X hx).2,?_,res_partners L (Route.labels L)⟩
  rw [card_sdiff_of_subset (mem_powersetCard.mp L.face).1,L.ground,(mem_powersetCard.mp L.face).2]

theorem smallEdges (L : Link S B U) (x : ℕ) (hg : g B U = x) (hi : x ≤ 61)
    (nonempty : (smallSet B (Route.marks S B U)).Nonempty) :
    ∃ l t : ℕ, 2 ≤ l ∧ l ≤ x+5 ∧
      SmallEdges S B (Route.marks S B U) U x l t (Route.groups S B U).card := by
  let M := Route.marks S B U
  let A := res B U
  let Q := support S B M U
  let D := touched S B M U
  let l := D.card
  have h := marksModel L
  change Walks.SmallMarks (S \ U) A Q at h
  have hc : A.card = x+5 := by
    have p := res_card B U
    unfold g at hg
    change (A.card : ℤ) = _ at p
    omega
  have dEq : D = Walks.marked A Q := rfl
  have HD : D ⊆ A := filter_subset _ _
  have hl : l ≤ x+5 := by
    have p := card_le_card HD
    change l ≤ A.card at p
    omega
  have eq := (support_map L (Route.labels L).sub).1
  change Q.image (fun a => insert a U) = smallSet B M at eq
  have nq : Q.Nonempty := by
    obtain ⟨T,hT⟩ := nonempty
    change T ∈ smallSet B M at hT
    rw [← eq] at hT
    obtain ⟨a,ha,_⟩ := mem_image.mp hT
    exact ⟨a,ha⟩
  have ll : 2 ≤ l := by
    obtain ⟨a,am⟩ := nq
    obtain ⟨b,bm,ne,eq,pat⟩ := h.partners a am
    have sub : A.filter (a ∈ ·) ⊆ D := by
      intro X hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,⟨a,mem_inter.mpr ⟨(mem_filter.mp hx).2,am⟩⟩⟩
    have c := card_le_card sub
    change (A.filter (a ∈ ·)).card ≤ l at c
    rcases pat with h|⟨h,_⟩ <;> omega
  have hd : A.card ≤ 66 := by omega
  obtain ⟨t,mt,top,cap,witness⟩ := Walks.cap_choice h nq
  have badEq : (∑ X ∈ A, ∑ Y ∈ A, Walks.bad X Y) = (N B U).toNat := by
    have z := congrArg Int.toNat (res_bad L)
    change ((↑(∑ X ∈ A, ∑ Y ∈ A, Walks.bad X Y) : ℤ).toNat) = (N B U).toNat at z
    simpa only [Int.toNat_natCast] using z
  have data : SmallData S B M U x l := by
    refine ⟨rfl,?_,?_,?_,?_⟩
    · intro u
      apply Walks.marked_label_bound h
      rw [← dEq,hc]
      exact u
    · intro X hx
      exact Walks.marked_two h (dEq ▸ hx)
    · have p := Walks.marked_bad h
      rw [badEq,← dEq,show (Walks.ordinary A Q).card = A.card-D.card by
        have c := card_filter_add_card_filter_not (s := A) (fun X => (X ∩ Q).Nonempty)
        change D.card + (Walks.ordinary A Q).card = A.card at c
        omega,hc] at p
      exact p
    · intro a am three
      change (A.filter (a ∈ ·)).card = 3 at three
      obtain ⟨b,bm,ne,eq,pat⟩ := h.partners a am
      rcases pat with two|⟨p,dis⟩
      · omega
      have r := Walks.disjoint_pair_bad h ne.symm eq p dis
      rw [hc,badEq] at r
      omega
  have coarse := Walks.marked_bound15 h nq hd
  have fine := Walks.marked_bound h hd t (by omega) (fun T ht =>
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (cap T ht))
  change (∑ X ∈ res B U, ∑ Y ∈ res B U, if (X ∩ Y).card = 3 then (1:ℤ) else 0) ≤ _ at coarse fine
  rw [res_pairs L 3,← dEq,hc] at coarse fine
  have need : 12 < t → ∃ H ∈ extLevel S U 8, degree B H = t := by
    intro high
    obtain ⟨T,hT,fr⟩ := witness high
    exact ⟨U ∪ T,res_ext L hT,by rw [← res_degree B (mem_powersetCard.mp hT).1]; exact_mod_cast fr⟩
  have fit : 12 < t → t+l+3*(Route.groups S B U).card ≤ x+5 := by
    intro high
    obtain ⟨T,hT,fr⟩ := witness high
    have dis := Walks.marked_clique_disjoint h (mem_powersetCard.mp hT).2 (by omega)
    rw [← dEq] at dis
    have gd : Disjoint (Route.patch (Route.groups S B U)) D := by
      apply disjoint_left.mpr
      intro X hx hd
      obtain ⟨a,ha⟩ := (mem_filter.mp hd).2
      have p := Route.group_member_no_mark L hx a (mem_inter.mp ha).1
      have q := (mem_filter.mp (mem_inter.mp ha).2).2
      have v := (mem_filter.mp q).2
      unfold w at v
      omega
    have fit := Route.group_cut (T := T) L D HD gd dis.symm (mem_powersetCard.mp hT).2
    change (A.filter (T ⊆ ·)).card+3*(Route.groups S B U).card+D.card ≤ A.card at fit
    rw [fr,hc] at fit
    omega
  refine ⟨l,t,ll,hl,⟨⟨need⟩,data,mt,top,fit,?_,?_⟩⟩
  · exact fine
  · exact coarse
end SmallBridge


/- For a large mark with 17 ≤ g ≤ 31, use the walk bound
   on the same residual family. -/
set_option autoImplicit false
namespace SmallBridge
open Finset GlobalCounting LocalCost
variable {α : Type*} [DecidableEq α]
variable {S U : Finset α} {B : Finset (Finset α)}

theorem largeEdges (L : Link S B U) (x : ℕ) (hg : g B U = (x:ℤ))
    (_lo : 17 ≤ x) (hi : x ≤ 31) :
    ∀ T ∈ extLevel S U 6, largeMark S B T → n B U 3 ≤ vLarge x (w B T).toNat := by
  intro T ht hm
  obtain ⟨a,ha,rfl⟩ := extension_one L ht
  let T := insert a U
  let A := res B U
  let V := (S \ U).erase a
  let i := (w B T).toNat
  have ty : i = 4 ∨ i = 6 := by
    have ty0 := hm.1
    change w B T = 4 ∨ w B T = 6 at ty0
    rcases ty0 with h|h
    · exact Or.inl (by simp [i,h])
    · exact Or.inr (by simp [i,h])
  have wi : (i:ℤ) = w B T := by
    change (Int.toNat (w B T) : ℤ) = _
    have p := hm.1
    change w B T = 4 ∨ w B T = 6 at p
    rcases p with h|h <;> omega
  have ac : A.card = x+5 := by
    have p := res_card B U
    change (A.card : ℤ) = degree B U at p
    unfold g at hg
    omega
  have fc : (A.filter (a ∈ ·)).card = i+1 := by
    have p := (point_proj B ha).2
    change ((A.filter (a ∈ ·)).card : ℤ) = degree B T at p
    unfold w at wi
    omega
  have vs : ∀ b ∈ V, b ∉ T ∧ b ∈ S := by
    intro b hb
    obtain ⟨ne,bu⟩ := mem_erase.mp hb
    exact ⟨by simp [T,ne,(mem_sdiff.mp bu).2],(mem_sdiff.mp bu).1⟩
  have tsub : T ⊆ S := (mem_powersetCard.mp (mem_filter.mp ht).1).1
  have tc : T.card = 6 := (mem_powersetCard.mp (mem_filter.mp ht).1).2
  have im : V.image (fun b => insert b T) ⊆ extLevel S T 7 := by
    intro D hd
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    obtain ⟨bn,bs⟩ := vs b hb
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset bs tsub,
      by rw [card_insert_of_notMem bn,tc]⟩,subset_insert _ _⟩
  have inj : Set.InjOn (fun b => insert b T) ↑V := by
    intro b hb c hc e
    change insert b T = insert c T at e
    have bm : b ∈ insert c T := e ▸ mem_insert_self b T
    rcases mem_insert.mp bm with rfl|h
    · rfl
    exact False.elim ((vs b hb).1 h)
  have val : ∀ b ∈ V,
      (((A.filter (a ∈ ·)).filter (b ∈ ·)).card : ℤ) = degree B (insert b T) := by
    intro b hb
    have bs : b ∈ S \ U := (mem_erase.mp hb).2
    have sub : ({a,b}:Finset α) ⊆ S \ U := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact ha
      · exact bs
    have f : (A.filter (a ∈ ·)).filter (b ∈ ·) = A.filter ({a,b} ⊆ ·) := by
      ext Z
      simp only [mem_filter,insert_subset_iff,singleton_subset_iff]
      tauto
    have eq : U ∪ ({a,b}:Finset α) = insert b T := by
      ext z
      simp [T]
      tauto
    rw [f,res_degree B sub,eq]
  have spare : (∑ b ∈ V, max 0 ((((A.filter (a ∈ ·)).filter (b ∈ ·)).card : ℤ)-1)) ≤ (i:ℤ)-4 := by
    have p := mark_budget L ht hm
    have eq : (∑ b ∈ V, max 0 ((((A.filter (a ∈ ·)).filter (b ∈ ·)).card : ℤ)-1)) =
      ∑ D ∈ V.image (fun b => insert b T), max 0 (degree B D-1) := by
      rw [sum_image inj]
      exact sum_congr rfl fun b hb => by rw [val b hb]
    rw [eq,wi]
    exact (sum_le_sum_of_subset_of_nonneg im fun D _ _ => le_max_left 0 (degree B D-1)).trans p
  have h := Walks.large_bound (S \ U) A a i
    (by rw [card_sdiff_of_subset (mem_powersetCard.mp L.face).1,L.ground,(mem_powersetCard.mp L.face).2])
    (fun X hx => (res_fit L X hx).1) (fun X hx => (res_fit L X hx).2) ha ty fc (by omega) spare
  change (∑ X ∈ res B U, ∑ Y ∈ res B U, if (X ∩ Y).card = 3 then (1:ℤ) else 0) ≤ _ at h
  rw [res_pairs L 3,ac] at h
  change n B U 3 ≤ (Walks.star (x+5-i-1) : ℤ)+2*(x+5-i-1 : ℕ)+(if i=6 then 4 else 0) at h
  exact h
end SmallBridge


/- For 11 ≤ g ≤ 61, separate the links already handled by the fill
   estimate before using the two edge bounds. -/
namespace Assembly2213.Final
open Finset GlobalCounting
variable {α : Type*} [DecidableEq α]

theorem ordinary_middle (S : Finset α) (B : Finset (Finset α)) (U : Finset α)
    (L : LocalCost.Link S B U)
    (lo : 11≤g B U) (hi : g B U≤61)
    (fill : g B U≤16 → ¬ ((∀ T∈Route.marks S B U,w B T=1∨w B T=2) →
      g B U≤10 ∧ (g B U=10→(Route.marks S B U).Nonempty)))
    (notonly : ¬ ∀ T∈Route.marks S B U,32≤g B U ∧ (w B T=4∨w B T=6)) :
    Route.bill S B U ≤ LocalCost.balance S B U := by
  classical
  let M := Route.marks S B U
  let x := (g B U).toNat
  have hg : g B U = (x:ℤ) := (Int.toNat_of_nonneg (by omega : 0≤g B U)).symm
  have lox : 11≤x := by omega
  have hix : x≤61 := by omega
  have labels := Route.labels L
  have allowed (T : Finset α) (ht : T∈M) : w B T=1∨w B T=2∨w B T=4∨w B T=6 :=
    labels.allowed T ht
  by_cases largeX : 32≤x
  · have small : (LocalCost.smallSet B M).Nonempty := by
      by_contra hz
      apply notonly
      intro T ht
      have cases := allowed T ht
      have no : ¬(w B T=1∨w B T=2) := fun h=>hz ⟨T,mem_filter.mpr ⟨ht,h⟩⟩
      exact ⟨by omega,by omega⟩
    obtain ⟨l,t,_,_,r⟩ := SmallBridge.smallEdges L x hg hix small
    exact LocalCost.mixed_complete L labels hg largeX hix r small
  · have h31 : x≤31 := by omega
    by_cases has : ∃ T∈M,w B T=4∨w B T=6
    · have h17 : 17≤x := by
        by_contra h
        apply fill (by omega)
        intro onlySmall
        obtain ⟨T,ht,hh⟩ := has
        have hh' := onlySmall T ht
        exfalso
        omega
      have edges := SmallBridge.largeEdges L x hg h17 h31
      have data : (LocalCost.smallSet B M).Nonempty →
          ∃ l t, LocalCost.SmallEdges S B M U x l t (Route.groups S B U).card := by
        intro ne
        obtain ⟨l,t,_,_,r⟩ := SmallBridge.smallEdges L x hg hix ne
        exact ⟨l,t,r⟩
      exact LocalCost.large_complete L labels hg h17 h31 has edges data
    · have only (T : Finset α) (ht : T∈M) : w B T=1∨w B T=2 := by
        have a := allowed T ht
        have b : ¬(w B T=4∨w B T=6) := fun h=>has ⟨T,ht,h⟩
        omega
      have ne : (LocalCost.smallSet B M).Nonempty := by
        by_contra n
        apply notonly
        intro T ht
        exact False.elim (n ⟨T,mem_filter.mpr ⟨ht,only T ht⟩⟩)
      obtain ⟨l,t,_,_,r⟩ := SmallBridge.smallEdges L x hg hix ne
      exact LocalCost.only_small_complete L labels hg lox h31 r ne only

theorem all_local_paid (S : Finset α) (B : Finset (Finset α)) (m : Route.Model S B) :
    0≤∑ U∈S.powersetCard 5,LocalCost.balance S B U := by
  apply all_except_middle_marked S B m
  intro U hu _ lo hi fill notonly
  exact ordinary_middle S B U (m.lk hu) lo hi fill notonly

end Assembly2213.Final




/- Combine the local payments with the global identities. -/
set_option autoImplicit false
namespace Assembly2213
open Finset GlobalCounting
variable {α : Type*} [DecidableEq α]

theorem k4row_eq (i : ℕ) (hi : i ≤ 6) : k4row i = PositiveForms.k4 6 6 i := by
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem k5row_eq (i : ℕ) (hi : i ≤ 6) : k5row i = PositiveForms.k5 6 6 i := by
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem k8row_eq (i : ℕ) (hi : i ≤ 9) : k8row i = PositiveForms.k8 9 9 i := by
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem weighted4_eq (S : Finset α) (B : Finset (Finset α)) :
    weightedPair (S.powersetCard 6) (w B) k4row =
      DoubleForms.pair PositiveForms.k4 (S.powersetCard 6) (S.powersetCard 6) (w B) (w B) := by
  unfold weightedPair DoubleForms.pair
  apply sum_congr rfl
  intro T ht
  apply sum_congr rfl
  intro R hr
  have ct := (mem_powersetCard.mp ht).2
  have cr := (mem_powersetCard.mp hr).2
  have hi := (card_le_card (inter_subset_left : T ∩ R ⊆ T)).trans ct.le
  rw [ct,cr,k4row_eq _ hi]

theorem weighted5_eq (S : Finset α) (B : Finset (Finset α)) :
    weightedPair (S.powersetCard 6) (w B) k5row =
      DoubleForms.pair PositiveForms.k5 (S.powersetCard 6) (S.powersetCard 6) (w B) (w B) := by
  unfold weightedPair DoubleForms.pair
  apply sum_congr rfl
  intro T ht
  apply sum_congr rfl
  intro R hr
  have ct := (mem_powersetCard.mp ht).2
  have cr := (mem_powersetCard.mp hr).2
  have hi := (card_le_card (inter_subset_left : T ∩ R ⊆ T)).trans ct.le
  rw [ct,cr,k5row_eq _ hi]

theorem pair8_eq (S : Finset α) (B : Finset (Finset α)) (fit : B ⊆ S.powersetCard 9) :
    pairSum B k8row =
      DoubleForms.pair PositiveForms.k8 B B (fun _ => 1) (fun _ => 1) := by
  unfold pairSum DoubleForms.pair
  apply sum_congr rfl
  intro X hx
  apply sum_congr rfl
  intro Y hy
  have cx := (mem_powersetCard.mp (fit hx)).2
  have cy := (mem_powersetCard.mp (fit hy)).2
  have hi := (card_le_card (inter_subset_left : X ∩ Y ⊆ X)).trans cx.le
  rw [cx,cy,k8row_eq _ hi]
  simp

theorem near_eq (S : Finset α) (B : Finset (Finset α)) (U : Finset α) :
    LocalCost.near S B U = highThrough S B U := by
  unfold LocalCost.near LocalCost.extLevel highThrough high
  ext D
  simp only [mem_filter]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem rates_eq (x : ℤ) : LocalCost.rate x = DoubleCenters.rate (DoubleCenters.band x) := by
  unfold LocalCost.rate DoubleCenters.band
  by_cases h1 : x < 31
  · simp [h1,DoubleCenters.rate]
  by_cases h2 : x < 34
  · simp [h1,h2,DoubleCenters.rate]
  by_cases h3 : x < 37
  · simp [h1,h2,h3,DoubleCenters.rate]
  by_cases h4 : x < 39
  · simp [h1,h2,h3,h4,DoubleCenters.rate]
  by_cases h5 : x < 42
  · simp [h1,h2,h3,h4,h5,DoubleCenters.rate]
  by_cases h6 : x < 46
  · simp [h1,h2,h3,h4,h5,h6,DoubleCenters.rate]
  by_cases h7 : x < 53
  · simp [h1,h2,h3,h4,h5,h6,h7,DoubleCenters.rate]
  by_cases h8 : x < 70
  · simp [h1,h2,h3,h4,h5,h6,h7,h8,DoubleCenters.rate]
  by_cases h9 : x < 100
  · simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,DoubleCenters.rate]
  by_cases h10 : x < 180
  · simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,DoubleCenters.rate]
  · simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,DoubleCenters.rate]

theorem Ccredit_eq (x j : ℤ) :
    LocalCost.Ccredit x j = EightPrices.Ccredit x j := by
  unfold LocalCost.Ccredit EightPrices.Ccredit EightPrices.cMilli EightPrices.sMilli DoubleCenters.z
  rw [rates_eq]
  by_cases h1 : j=13
  · simp [h1]
  by_cases h2 : j=14
  · simp [h2]
  by_cases h3 : j=15
  · simp [h3]
  by_cases h4 : j=16
  · simp [h4]
  by_cases h5 : j=17
  · simp [h5]
  · simp [h1,h2,h3,h4,h5]

private def slopeAt (b : Fin 11) : ℤ :=
  match b.val with
  | 1=>49999 | 2=>82378 | 3=>92328 | 4=>112167 | 5=>129555
  | 6=>162323 | 7=>205529 | 8=>236295 | 9=>274229 | 10=>327190
  | _ => 0

private def interceptAt (b : Fin 11) : ℤ :=
  match b.val with
  | 1=>-1523286 | 2=>-2640570 | 3=>-3008012 | 4=>-3776125 | 5=>-4496882
  | 6=>-6018661 | 7=>-8285878 | 8=>-10320667 | 9=>-13261495 | 10=>-19031881
  | _=>0

private theorem slopes_eq (x : ℤ) :
    LocalCost.slope x = slopeAt (DoubleCenters.band x) ∧
      LocalCost.intercept x = interceptAt (DoubleCenters.band x) := by
  unfold LocalCost.slope LocalCost.intercept DoubleCenters.band
  by_cases h1 : x < 31
  · simp [h1,slopeAt,interceptAt]
  by_cases h2 : x < 34
  · simp [h1,h2,slopeAt,interceptAt]
  by_cases h3 : x < 37
  · simp [h1,h2,h3,slopeAt,interceptAt]
  by_cases h4 : x < 39
  · simp [h1,h2,h3,h4,slopeAt,interceptAt]
  by_cases h5 : x < 42
  · simp [h1,h2,h3,h4,h5,slopeAt,interceptAt]
  by_cases h6 : x < 46
  · simp [h1,h2,h3,h4,h5,h6,slopeAt,interceptAt]
  by_cases h7 : x < 53
  · simp [h1,h2,h3,h4,h5,h6,h7,slopeAt,interceptAt]
  by_cases h8 : x < 70
  · simp [h1,h2,h3,h4,h5,h6,h7,h8,slopeAt,interceptAt]
  by_cases h9 : x < 100
  · simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,slopeAt,interceptAt]
  by_cases h10 : x < 180
  · simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,slopeAt,interceptAt]
  · simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,slopeAt,interceptAt]

open DoubleCenters in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem oldCoeff : ∀ b : Fin 11,
    creditScale*slopeAt b ≤ 1000000*(4*rate b*(t b 5-v b)) ∧
    creditScale*interceptAt b ≤ 1000000*(8708*rate b*v b) := by decide

theorem old_floor (x : ℤ) (hx : 0 ≤ x) :
    DoubleCenters.creditScale * LocalCost.old x ≤ 136000 * DoubleCenters.Acredit x := by
  let b := DoubleCenters.band x
  let aa := 4*DoubleCenters.rate b*(DoubleCenters.t b 5-DoubleCenters.v b)
  let bb := 8708*DoubleCenters.rate b*DoubleCenters.v b
  let c := DoubleCenters.creditScale
  have cPos : 0 ≤ c := by decide
  have h := oldCoeff b
  have hS := (slopes_eq x).1
  have hI := (slopes_eq x).2
  have h1 : c * LocalCost.slope x ≤ 1000000 * aa := by rw [hS]; exact h.1
  have h2 : c * LocalCost.intercept x ≤ 1000000 * bb := by rw [hI]; exact h.2
  have h3 := add_le_add (mul_le_mul_of_nonneg_right h1 hx) h2
  have h4 := mul_le_mul_of_nonneg_left h3 hx
  have lEq : x * (c * LocalCost.slope x * x + c * LocalCost.intercept x) =
      c * (x * (LocalCost.slope x * x + LocalCost.intercept x)) := by
    simp only [mul_add]
    ac_rfl
  have rEq : x * (1000000 * aa * x + 1000000 * bb) =
      1000000 * (x * (aa*x+bb)) := by
    simp only [mul_add]
    ac_rfl
  have ae : DoubleCenters.Acredit x = x*(aa*x+bb) := by
    unfold DoubleCenters.Acredit aa bb b
    simp only [mul_add]
    ac_rfl
  rw [lEq,rEq,← ae] at h4
  unfold c at h4
  unfold DoubleCenters.creditScale at h4 ⊢
  unfold LocalCost.old
  omega

theorem price_floor_bridge (x j : ℤ) :
    100000000 * LocalCost.price x j ≤ 136000 * EightPrices.Ccredit x j := by
  unfold LocalCost.price
  rw [Ccredit_eq]
  omega

/-- No extra sign premise on the residual weights beyond coverage.
    Note the explicit remaining premise on the sum of local costs plus credits. -/
theorem contradiction_from_payout (S : Finset α) (B : Finset (Finset α))
    (ground : S.card = 25) (fit : B ⊆ S.powersetCard 9) (size : B.card = 2212)
    (cover : ∀ T ∈ S.powersetCard 6, ∃ C ∈ B, T ⊆ C)
    (paid : 0 ≤ 1041440400 * (∑ U ∈ S.powersetCard 5, scaledCost S B U) +
      22800375 * weightedPair (S.powersetCard 6) (w B) k4row +
      4015088 * weightedPair (S.powersetCard 6) (w B) k5row +
      6675900000 * pairSum B k8row) : False := by
  have h := double_balance S B ground fit size
  have hr := residual_nonnegative S B cover
  omega


theorem y_eq (j : ℤ) : yHundredths j = DoubleCenters.y j := rfl
theorem z_eq (j : ℤ) : zHundredths j = DoubleCenters.z j := rfl

theorem physical_cross (B : Finset (Finset α)) (D : Finset α) (d : D.card = 8) :
    EightPrices.crossIncidence B D (degree B D) (g B) := by
  unfold EightPrices.crossIncidence EightPrices.Hface
  constructor
  · rfl
  · exact (eight_cross_incidence B D d).symm

theorem physical_neighbors (S : Finset α) (B : Finset (Finset α)) (D : Finset α)
    (fit : B ⊆ S.powersetCard 9) (d : D.card = 8) :
    56*(degree B D-1)+7*EightPrices.neighbors (high S B) (degree B) D ≤
      2*EightPrices.wcontain D (w B) := by
  unfold EightPrices.neighbors EightPrices.wcontain
  rw [← sum_filter]
  exact neighbor_surplus S B fit d

theorem physical_delete (S : Finset α) (B : Finset (Finset α))
    (ground : S.card = 25) (fit : B ⊆ S.powersetCard 9) (D : Finset α) (M : ℕ → ℤ) :
    (∑ U ∈ S.powersetCard 5, M (D∩U).card*(4*g B U)) =
      ∑ T ∈ S.powersetCard 6, DoubleCenters.drop M (D∩T).card*w B T := by
  have h := MixedDeletion.mixed B id (fun _=>1) ground
    (fun X hx => (mem_powersetCard.mp (fit hx)).1)
    (fun X hx => (mem_powersetCard.mp (fit hx)).2) D M
  exact h

theorem physical_ov8 (S : Finset α) (B : Finset (Finset α))
    (ground : S.card=25) (fit : B ⊆ S.powersetCard 9) (size : B.card=2212)
    (cover : ∀ T ∈ S.powersetCard 6, ∃ X ∈ B, T ⊆ X) :
    let E := high S B
    let f := DoubleForms.new8w (degree B)
    EightPrices.mass1 E f*EightPrices.mass1 E f ≤
      6220*EightPrices.mass1 E f+9*EightPrices.relWeight E f (share B) := by
  have h := (y_overlap S B ground fit size cover).2
  simp only [y_eq] at h
  rw [sharedWeight_rel] at h
  unfold EightPrices.mass1 EightPrices.relWeight DoubleForms.new8w DoubleCenters.V8
  simpa only [mul_comm] using h

theorem physical_ov5 (S : Finset α) (B : Finset (Finset α))
    (ground : S.card=25) (fit : B ⊆ S.powersetCard 9) (size : B.card=2212)
    (cover : ∀ T ∈ S.powersetCard 6, ∃ X ∈ B, T ⊆ X) :
    let E := high S B
    let f := fun D => DoubleCenters.z (degree B D)
    EightPrices.mass1 E f*EightPrices.mass1 E f ≤
      1555*EightPrices.mass1 E f+9*EightPrices.relWeight E f EightPrices.rel7 := by
  have h := (z_overlap S B ground fit size cover).2
  simp only [z_eq] at h
  unfold EightPrices.mass1 EightPrices.relWeight EightPrices.rel7
  change _ ≤ _ + 9 * ∑ D ∈ high S B, ∑ R ∈ high S B,
    (if (D∩R).card=7 then 1 else 0)*(DoubleCenters.z (degree B D)*DoubleCenters.z (degree B R))
  have eq : (∑ D ∈ high S B, ∑ R ∈ high S B,
    (if (D∩R).card=7 then 1 else 0)*(DoubleCenters.z (degree B D)*DoubleCenters.z (degree B R))) =
    meet7Weight (high S B) (fun D=>DoubleCenters.z (degree B D)) := by
    unfold meet7Weight
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro R _
    split <;> simp
  rw [eq]
  simpa only [mul_comm] using h

theorem physical_credit (S : Finset α) (B : Finset (Finset α))
    (ground : S.card=25) (fit : B ⊆ S.powersetCard 9) (size : B.card=2212)
    (cover : ∀ T ∈ S.powersetCard 6, ∃ X ∈ B, T ⊆ X) :
    DoubleForms.factor*(∑ U ∈ S.powersetCard 5, DoubleCenters.Acredit (g B U))+
      (DoubleForms.grandScale/100000000)*(∑ D ∈ high S B, ∑ U ∈ D.powersetCard 5,
        EightPrices.Ccredit (g B U) (degree B D)) ≤
    261600608578032617531285700000000000000 * weightedPair (S.powersetCard 6) (w B) k4row +
    46067201276047250374542297600000000000 * weightedPair (S.powersetCard 6) (w B) k5row +
    76596086810242724138401680000000000000000 * pairSum B k8row := by
  have fitE : high S B ⊆ S.powersetCard 8 := filter_subset _ _
  have range : ∀ D ∈ high S B,13≤degree B D ∧ degree B D≤17 := fun D hd =>
    ⟨(mem_filter.mp hd).2,degree8_cap ground fit (fitE hd)⟩
  have surplus : ∀ D ∈ high S B, ∀ U ∈ D.powersetCard 5, 0 ≤ g B U + 5 - degree B D := by
    intro D hd U hu
    have h := degree_mono (B:=B) (mem_powersetCard.mp hu).1
    unfold g
    omega
  have H := EightPrices.globalCredit S B (high S B) (g B) (w B) (degree B)
    ground fit fitE size
    (fun D hd => physical_cross B D (mem_powersetCard.mp (fitE hd)).2) range
    (fun U hu => g_nonnegative S B ground fit cover U hu)
    (fun T ht => w_nonnegative S B cover T ht)
    surplus (excess_total S B ground fit size).2
    (fun U hu => link_identity S B ground fit U hu)
    (physical_delete S B ground fit)
    (fun D hd => physical_neighbors S B D fit (mem_powersetCard.mp (fitE hd)).2)
    (share B) (fun D hd R hr => share_supported S B fit D R hd hr)
    (physical_ov8 S B ground fit size cover) (physical_ov5 S B ground fit size cover)
  rw [weighted4_eq,weighted5_eq,pair8_eq S B fit]
  exact H

theorem old_grand (x : ℤ) (hx : 0≤x) :
    11948989542397864965590662080000000000000 * LocalCost.old x ≤
      DoubleForms.factor*DoubleCenters.Acredit x := by
  have h := mul_le_mul_of_nonneg_left (old_floor x hx) (show 0≤DoubleForms.factor by decide)
  unfold DoubleForms.factor at h ⊢
  unfold DoubleCenters.creditScale at h
  omega

theorem price_grand (x j : ℤ) :
    11948989542397864965590662080000000000000 * LocalCost.price x j ≤
      (DoubleForms.grandScale/100000000)*EightPrices.Ccredit x j := by
  have h := mul_le_mul_of_nonneg_left (price_floor_bridge x j)
    (show 0≤DoubleForms.grandScale/100000000 by decide)
  unfold DoubleForms.grandScale at h ⊢
  omega

theorem credit_reindex (S : Finset α) (B : Finset (Finset α)) :
    (∑ U ∈ S.powersetCard 5, ∑ D ∈ LocalCost.near S B U, LocalCost.price (g B U) (degree B D)) =
      ∑ D ∈ high S B, ∑ U ∈ D.powersetCard 5, LocalCost.price (g B U) (degree B D) := by
  simp only [near_eq,highThrough,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hd
  rw [← sum_filter]
  have sub := (mem_powersetCard.mp (mem_filter.mp hd).1).1
  have cut : (S.powersetCard 5).filter (· ⊆ D)=D.powersetCard 5 := by
    ext U
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨Finset.Subset.trans h.1 sub,h.2⟩,h.1⟩⟩
  rw [cut]

/-- Global contradiction conditional solely on the final local/routing sum.
    The scale is exactly grandScale / 136000. -/
theorem contradiction_from_local_balance (S : Finset α) (B : Finset (Finset α))
    (ground : S.card=25) (fit : B ⊆ S.powersetCard 9) (size : B.card=2212)
    (cover : ∀ T ∈ S.powersetCard 6, ∃ X ∈ B, T ⊆ X)
    (localPaid : 0≤∑ U ∈ S.powersetCard 5, LocalCost.balance S B U) : False := by
  have glob := physical_credit S B ground fit size cover
  have old := sum_le_sum (fun U hu => old_grand (g B U) (g_nonnegative S B ground fit cover U hu))
  have price := sum_le_sum (fun D (_:D∈high S B) =>
    sum_le_sum (fun U (_:U∈D.powersetCard 5)=>price_grand (g B U) (degree B D)))
  simp only [← mul_sum] at old price
  rw [← credit_reindex] at price
  unfold LocalCost.balance at localPaid
  simp only [sum_add_distrib] at localPaid
  have localScaled := mul_le_mul_of_nonneg_left localPaid
    (show 0≤(11948989542397864965590662080000000000000:ℤ) by decide)
  simp only [mul_add,mul_zero] at localScaled
  have H := double_balance S B ground fit size
  have Hr := residual_nonnegative S B cover
  have Hscaled := congrArg (fun x : ℤ => 11473522193298689935200000000000*x) H
  simp only [mul_add] at Hscaled
  -- Numeric coefficient equalities are exactly grandScale divided by
  -- 141635894400000; residual stays nonnegative.
  omega

theorem no_small_cover_from_local_balance (S : Finset α) {ι : Type*}
    (I : Finset ι) (A : ι → Finset α) (ground : S.card=25)
    (fit : ∀ i ∈ I,A i∈S.powersetCard 9)
    (cover : ∀ T∈S.powersetCard 6,∃ i∈I,T⊆A i)
    (localPaid : ∀ B : Finset (Finset α), B ⊆ S.powersetCard 9 → B.card=2212 →
      (∀ T ∈ S.powersetCard 6, ∃ X ∈ B,T⊆X) → 0≤∑ U∈S.powersetCard 5, LocalCost.balance S B U) :
    2213≤I.card := by
  by_contra hn
  obtain ⟨B,hfit,hs,hcov⟩ := normalize S I A ground (by omega) fit cover
  exact contradiction_from_local_balance S B ground hfit hs hcov (localPaid B hfit hs hcov)

end Assembly2213







/- Final bridge: no local-payment hypothesis remains. -/
namespace Assembly2213
open Finset

theorem covering_2213 {α ι : Type*} [DecidableEq α]
    (S : Finset α) (I : Finset ι) (A : ι → Finset α)
    (ground : S.card=25)
    (fit : ∀ i∈I, A i∈S.powersetCard 9)
    (cover : ∀ T∈S.powersetCard 6, ∃ i∈I, T⊆A i) :
    2213≤I.card := by
  apply no_small_cover_from_local_balance S I A ground fit cover
  intro B hfit _ hcover
  exact Final.all_local_paid S B ⟨ground,hfit,hcover⟩

end Assembly2213


/-- Specialization for the statement sheet. The theorem above allows both
    types to have arbitrary, independent universe levels. -/
theorem Paper050.indexed_cover :
    ∀ {P J : Type} [DecidableEq P] (X : Finset P) (R : Finset J) (row : J → Finset P),
      X.card = 25 →
      (∀ j ∈ R, row j ∈ X.powersetCard 9) →
      (∀ U ∈ X.powersetCard 6, ∃ j ∈ R, U ⊆ row j) →
      2213 ≤ R.card :=
  @Assembly2213.covering_2213.{0,0}
