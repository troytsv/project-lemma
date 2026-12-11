import Core020

namespace OneOverlap020

open Finset Two020

def sumPairs {p : ℕ} (S : Finset (G p)) (d : G p) : Finset (G p × G p) :=
  (S ×ˢ S).filter (fun xy => xy.1 + xy.2 = d)

def doubled {p : ℕ} (S : Finset (G p)) : Finset (G p) :=
  S.image (fun x => x + x)

theorem pointwise_parity_bound {p : ℕ} (A B : Finset (G p))
    (ha : ∀ x ∈ A, -x ∈ A) (hb : ∀ x ∈ B, -x ∈ B) (rot : Rot A B)
    (d : G p) :
    2 ≤ (sumPairs A d).card + (sumPairs B d).card +
      (if d ∈ doubled (A ∪ B) then 1 else 0) := by
  have localBound (S : Finset (G p)) (hsub : S ⊆ A ∪ B) {x y : G p}
      (hx : x ∈ S) (hy : y ∈ S) (hsum : x + y = d) :
      2 ≤ (sumPairs S d).card + (if d ∈ doubled (A ∪ B) then 1 else 0) := by
    have hxy : (x,y) ∈ sumPairs S d := by simp [sumPairs, hx, hy, hsum]
    by_cases heq : x = y
    · subst y
      have hd : d ∈ doubled (A ∪ B) := mem_image.mpr ⟨x, hsub hx, hsum⟩
      have hpos : 0 < (sumPairs S d).card := card_pos.mpr ⟨_, hxy⟩
      simp only [hd, ite_true]
      omega
    · have hyx : (y,x) ∈ sumPairs S d := by
        simp [sumPairs, hx, hy, add_comm y x, hsum]
      have hne : (x,y) ≠ (y,x) := fun h => heq (congrArg Prod.fst h)
      have htwo : 2 ≤ (sumPairs S d).card := by
        by_contra! hsmall
        exact hne (card_le_one.mp (by omega) _ hxy _ hyx)
      omega
  rcases rot d with ⟨x,hx,y,hy,hd⟩ | ⟨x,hx,y,hy,hd⟩
  · have h := localBound A subset_union_left hx (ha y hy) (by simpa [sub_eq_add_neg] using hd)
    omega
  · have h := localBound B subset_union_right hx (hb y hy) (by simpa [sub_eq_add_neg] using hd)
    omega

def pairsWithSumIn {p : ℕ} (S T : Finset (G p)) : Finset (G p × G p) :=
  (S ×ˢ S).filter (fun xy => xy.1 + xy.2 ∈ T)

theorem sum_card_sumPairs {p : ℕ} (S T : Finset (G p)) :
    (∑ d ∈ T, (sumPairs S d).card) = (pairsWithSumIn S T).card := by
  have hmaps : ((pairsWithSumIn S T : Finset (G p × G p)) : Set (G p × G p)).MapsTo
      (fun xy => xy.1 + xy.2) ↑T := fun _ h => (mem_filter.mp h).2
  rw [card_eq_sum_card_fiberwise hmaps]
  apply sum_congr rfl
  intro d hd
  congr 1
  ext xy
  simp only [pairsWithSumIn, sumPairs, mem_filter]
  exact ⟨fun h => ⟨⟨h.1, h.2.symm ▸ hd⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem parity_bound_on_set {p : ℕ} (A B T : Finset (G p))
    (ha : ∀ x ∈ A, -x ∈ A) (hb : ∀ x ∈ B, -x ∈ B) (rot : Rot A B) :
    2 * T.card ≤ (pairsWithSumIn A T).card + (pairsWithSumIn B T).card +
      ((A ∪ B).filter (fun x => x + x ∈ T)).card := by
  have hmark : (T.filter (fun d => d ∈ doubled (A ∪ B))).card ≤
      ((A ∪ B).filter (fun x => x + x ∈ T)).card := by
    refine (card_le_card (t := ((A ∪ B).filter (fun x => x + x ∈ T)).image
      (fun x => x + x)) ?_).trans card_image_le
    intro d hd
    obtain ⟨hT, hdouble⟩ := mem_filter.mp hd
    obtain ⟨x,hx,hsum⟩ := mem_image.mp hdouble
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hsum.symm ▸ hT⟩, hsum⟩
  have hsplit : (∑ d ∈ T, (if d ∈ doubled (A ∪ B) then (1 : ℕ) else 0)) =
      (T.filter (fun d => d ∈ doubled (A ∪ B))).card := by
    rw [← Finset.sum_filter, sum_const]
    simp
  calc
    2 * T.card = ∑ _d ∈ T, (2 : ℕ) := by simp [mul_comm]
    _ ≤ ∑ d ∈ T, ((sumPairs A d).card + (sumPairs B d).card +
        (if d ∈ doubled (A ∪ B) then 1 else 0)) :=
      sum_le_sum (fun d _ => pointwise_parity_bound A B ha hb rot d)
    _ = (pairsWithSumIn A T).card + (pairsWithSumIn B T).card +
        (T.filter (fun d => d ∈ doubled (A ∪ B))).card := by
      rw [sum_add_distrib, sum_add_distrib, sum_card_sumPairs, sum_card_sumPairs, hsplit]
    _ ≤ _ := Nat.add_le_add_left hmark _

#print axioms parity_bound_on_set

def profile {p : ℕ} [NeZero p] (S : Finset (G p)) (i : ZMod p) : ℕ :=
  (fiber S i).card

def profileSquare {p : ℕ} [NeZero p] (S : Finset (G p)) (j : ZMod p) : ℕ :=
  ∑ i, profile S i * profile S (j - i)

def residue {p : ℕ} [NeZero p] (j : ZMod p) : Finset (G p) := fiber univ j

theorem count_projected_pairs {p : ℕ} [NeZero p] (S : Finset (G p)) (j : ZMod p) :
    (pairsWithSumIn S (residue j)).card = profileSquare S j := by
  classical
  have hm : ((pairsWithSumIn S (residue j) : Finset (G p × G p)) : Set (G p × G p)).MapsTo
      (fun xy => q p xy.1) (↑(univ : Finset (ZMod p))) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro i _hi
  rw [profile, profile, ← card_product]
  congr 1
  ext xy
  simp only [pairsWithSumIn, residue, mem_filter, mem_product,
    mem_fiber, mem_univ, true_and, map_add]
  constructor
  · rintro ⟨⟨⟨hx,hy⟩,hadd⟩,hfirst⟩
    refine ⟨⟨hx,hfirst⟩,hy,?_⟩
    rw [← hfirst, ← hadd]
    abel
  · rintro ⟨⟨hx,hfirst⟩,hy,hsecond⟩
    refine ⟨⟨⟨hx,hy⟩,?_⟩,hfirst⟩
    rw [hfirst,hsecond]
    abel

theorem count_zero_pairs {p : ℕ} (S : Finset (G p)) (hs : ∀ x ∈ S, -x ∈ S) :
    (sumPairs S 0).card = S.card := by
  symm
  apply card_bij (fun x _ => (x,-x))
  · intro x hx
    simp [sumPairs, hx, hs x hx]
  · intro x _ y _ h
    exact congrArg Prod.fst h
  · intro xy hxy
    have hm : (xy.1 ∈ S ∧ xy.2 ∈ S) ∧ xy.1 + xy.2 = 0 := by
      simpa [sumPairs] using hxy
    refine ⟨xy.1,hm.1.1,Prod.ext rfl ?_⟩
    change -xy.1 = xy.2
    calc
      -xy.1 = -xy.1 + (xy.1 + xy.2) := by simp [hm.2]
      _ = xy.2 := by abel

theorem count_nonzero_projected_pairs {p : ℕ} [NeZero p] (S : Finset (G p))
    (hs : ∀ x ∈ S, -x ∈ S) (j : ZMod p) :
    (pairsWithSumIn S ((residue j).erase 0)).card + (if j = 0 then S.card else 0) =
      profileSquare S j := by
  rw [← count_projected_pairs S]
  simp only [← sum_card_sumPairs]
  have hmem : 0 ∈ residue j ↔ j = 0 := by simp [residue, eq_comm]
  by_cases hj : j = 0
  · simpa only [ite_eq_left hj, count_zero_pairs S hs] using
      sum_erase_add (residue j) (fun d => (sumPairs S d).card) (hmem.mpr hj)
  · rw [ite_eq_right hj, add_zero, erase_eq_of_notMem (fun h => hj (hmem.mp h))]

theorem centered_rotation_profile_parity {p : ℕ} [Fact p.Prime] (htwo : (2 : ZMod p) ≠ 0)
    (A B : Finset (G p)) (ha : ∀ x ∈ A, -x ∈ A) (hb : ∀ x ∈ B, -x ∈ B)
    (rot : Rot A B) (hzero : 0 ∈ A ∪ B) (j : ZMod p) :
    2 * (p - if j = 0 then 1 else 0) + (if j = 0 then A.card + B.card + 1 else 0) ≤
      profileSquare A j + profileSquare B j + profile A (j / 2) + profile B (j / 2) := by
  classical
  let T := (residue j).erase 0
  let C := fiber (A ∪ B) (j / 2)
  have hT : T.card = p - if j = 0 then 1 else 0 := by
    have hcard : (residue j).card = p := row_card j
    have hm : 0 ∈ residue j ↔ j = 0 := by simp [residue, eq_comm]
    by_cases hj : j = 0
    · have h := card_erase_add_one (hm.mpr hj)
      change T.card + 1 = (residue j).card at h
      simp only [hj, ite_true]
      omega
    · have hn : 0 ∉ residue j := fun hm' => hj (hm.mp hm')
      simpa [T, hj, erase_eq_of_notMem hn] using hcard
  have hcenters : ((A ∪ B).filter (fun x => x + x ∈ T)) ⊆ C.erase 0 := by
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    obtain ⟨hn,hq⟩ := mem_erase.mp hd
    have hq' : q p x + q p x = j := by
      simpa [residue] using (mem_fiber.mp hq).2
    refine mem_erase.mpr ⟨fun heq => hn (by simp [heq]), mem_fiber.mpr ⟨hx,?_⟩⟩
    exact (eq_div_iff htwo).mpr (by simpa only [mul_two] using hq')
  have hC : (C.erase 0).card + (if j = 0 then 1 else 0) = C.card := by
    by_cases hj : j = 0
    · rw [ite_eq_left hj]
      exact card_erase_add_one (mem_fiber.mpr ⟨hzero, by simp [hj]⟩)
    · have hn : 0 ∉ C := by
        intro h0
        have hz : (0 : ZMod p) = j / 2 := by simpa using (mem_fiber.mp h0).2
        exact hj (by simpa using ((eq_div_iff htwo).mp hz).symm)
      rw [ite_eq_right hj, add_zero, erase_eq_of_notMem hn]
  have hCab : C.card ≤ profile A (j/2) + profile B (j/2) := by
    have hsub : C ⊆ fiber A (j/2) ∪ fiber B (j/2) := by
      intro x hx
      obtain ⟨hab,hq⟩ := mem_fiber.mp hx
      rcases mem_union.mp hab with hA | hB
      · exact mem_union_left _ (mem_fiber.mpr ⟨hA,hq⟩)
      · exact mem_union_right _ (mem_fiber.mpr ⟨hB,hq⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hcountA : (pairsWithSumIn A T).card + (if j = 0 then A.card else 0) =
      profileSquare A j := count_nonzero_projected_pairs A ha j
  have hcountB : (pairsWithSumIn B T).card + (if j = 0 then B.card else 0) =
      profileSquare B j := count_nonzero_projected_pairs B hb j
  have hmain := parity_bound_on_set A B T ha hb rot
  have hcenters' := card_le_card hcenters
  by_cases hj : j = 0
  · simp only [ite_eq_left hj] at hT hC hcountA hcountB ⊢
    omega
  · simp only [ite_eq_right hj] at hT hC hcountA hcountB ⊢
    omega

#print axioms centered_rotation_profile_parity

theorem symmetric_profile {p : ℕ} [NeZero p] (S : Finset (G p))
    (hs : ∀ x ∈ S, -x ∈ S) (i : ZMod p) : profile S (-i) = profile S i := by
  apply card_bij (fun x _ => -x)
  · intro x hx
    obtain ⟨hS, hq⟩ := mem_fiber.mp hx
    exact mem_fiber.mpr ⟨hs x hS, by rw [map_neg, hq, neg_neg]⟩
  · intro x _ y _ h
    exact neg_injective h
  · intro y hy
    obtain ⟨hS, hq⟩ := mem_fiber.mp hy
    exact ⟨-y, mem_fiber.mpr ⟨hs y hS, by rw [map_neg, hq]⟩, neg_neg _⟩

theorem even_card_of_symmetric_no_zero {p : ℕ}
    (hfix : ∀ x : G p, -x = x → x = 0) (S : Finset (G p)) :
    (∀ x ∈ S, -x ∈ S) → 0 ∉ S → Even S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hs h0
    by_cases he : S.Nonempty
    · obtain ⟨x,hx⟩ := he
      have hnx := hs x hx
      have hne : -x ≠ x := fun e => h0 ((hfix x e) ▸ hx)
      let U := (S.erase x).erase (-x)
      have hnxe : -x ∈ S.erase x := mem_erase.mpr ⟨hne, hnx⟩
      have hstrict : U ⊂ S := (erase_ssubset hnxe).trans (erase_ssubset hx)
      have hu : ∀ y ∈ U, -y ∈ U := by
        intro y hy
        obtain ⟨hynx,hy⟩ := mem_erase.mp hy
        obtain ⟨hyx,hy⟩ := mem_erase.mp hy
        refine mem_erase.mpr ⟨fun e => hyx (neg_injective e), mem_erase.mpr ⟨?_, hs y hy⟩⟩
        exact fun e => hynx (by simpa using congrArg Neg.neg e)
      have h0u : 0 ∉ U := fun h => h0 ((mem_erase.mp ((mem_erase.mp h).2)).2)
      obtain ⟨k,hk⟩ := ih U hstrict hu h0u
      have hU := card_erase_add_one hnxe
      change U.card + 1 = (S.erase x).card at hU
      have hS := card_erase_add_one hx
      exact ⟨k + 1, by omega⟩
    · simp [not_nonempty_iff_eq_empty.mp he]

theorem symmetric_card_mod_two {p : ℕ} (hfix : ∀ x : G p, -x = x → x = 0)
    (S : Finset (G p)) (hs : ∀ x ∈ S, -x ∈ S) :
    S.card % 2 = if (0 : G p) ∈ S then 1 else 0 := by
  have he := even_card_of_symmetric_no_zero hfix (S.erase 0) ?_ (notMem_erase _ _)
  · obtain ⟨k,hk⟩ := he
    by_cases h0 : (0 : G p) ∈ S
    · rw [ite_eq_left h0]
      have hc := card_erase_add_one h0
      omega
    · rw [erase_eq_of_notMem h0] at hk
      rw [ite_eq_right h0]
      omega
  · intro x hx
    obtain ⟨hne, hS⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨neg_ne_zero.mpr hne, hs x hS⟩

theorem profile_zero_card_mod_two {p : ℕ} [NeZero p]
    (hfix : ∀ x : G p, -x = x → x = 0)
    (S : Finset (G p)) (hs : ∀ x ∈ S, -x ∈ S) :
    profile S 0 % 2 = S.card % 2 := by
  rw [profile, symmetric_card_mod_two hfix S hs, symmetric_card_mod_two hfix (fiber S 0)]
  · simp
  · intro x hx
    obtain ⟨hS,hq⟩ := mem_fiber.mp hx
    exact mem_fiber.mpr ⟨hs x hS, by rw [map_neg, hq, neg_zero]⟩

theorem neg_fixed_eq_zero {p : ℕ} (hodd : ¬ 2 ∣ p) (x : G p) (hx : -x = x) : x = 0 := by
  have hnd : ¬ 2 ∣ p * p := fun h => (Nat.prime_two.dvd_mul.mp h).elim hodd hodd
  have hu : IsUnit (2 : G p) := ZMod.isUnit_prime_of_not_dvd Nat.prime_two hnd
  obtain ⟨unit, hu⟩ := hu
  have hmul : (unit : G p) * x = 0 := by
    rw [hu, two_mul]
    calc
      x + x = x + (-x) := by rw [hx]
      _ = 0 := add_neg_cancel x
  have hcancel := congrArg (fun y : G p => (↑unit⁻¹ : G p) * y) hmul
  simpa [← mul_assoc] using hcancel

theorem zero_mem_union_of_odd_total {p : ℕ} (hodd : ¬ 2 ∣ p) (A B : Finset (G p))
    (ha : ∀ x ∈ A, -x ∈ A) (hb : ∀ x ∈ B, -x ∈ B) (hab : Odd (A.card + B.card)) :
    (0 : G p) ∈ A ∪ B := by
  by_contra h
  obtain ⟨ka,hka⟩ := even_card_of_symmetric_no_zero (neg_fixed_eq_zero hodd) A ha
    (fun hA => h (mem_union_left _ hA))
  obtain ⟨kb,hkb⟩ := even_card_of_symmetric_no_zero (neg_fixed_eq_zero hodd) B hb
    (fun hB => h (mem_union_right _ hB))
  obtain ⟨k,hk⟩ := hab
  omega

#print axioms profile_zero_card_mod_two
#print axioms zero_mem_union_of_odd_total

end OneOverlap020
