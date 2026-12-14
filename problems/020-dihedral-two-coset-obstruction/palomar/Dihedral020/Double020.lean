module

public import Dihedral020.Rows020

@[expose] public section

namespace Two020

private theorem equal_of_translate_image {p : ℕ} [Fact p.Prime]
    (S : Finset (G p)) (hn : 0 < S.card) (hp : S.card < p) (u v : G p)
    (h : S.image (· - u) = S.image (· - v)) : u = v := by
  classical
  have hi (w : G p) : Function.Injective (fun x : G p => x - w) := by
    intro x y hxy
    exact sub_left_inj.mp hxy
  have hs := congrArg (fun T : Finset (G p) => ∑ z ∈ T, z) h
  simp only [Finset.sum_image (fun x _ y _ hxy => hi _ hxy), Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul] at hs
  have hm : (S.card : G p) * u = (S.card : G p) * v := sub_right_inj.mp hs
  have hc : S.card.Coprime p := by
    rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
    exact fun hd => (not_le_of_gt hp) (Nat.le_of_dvd hn hd)
  have hu : IsUnit (S.card : G p) :=
    (ZMod.isUnit_iff_coprime _ _).2 (hc.mul_right hc)
  exact hu.mul_left_cancel hm

theorem no_double {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (A B : Finset (G p))
    (hsupp : ∀ x ∈ A, q p x = 0 ∨ q p x = 1)
    (ha0 : 0 < (fiber A 0).card) (ha1 : 0 < (fiber A 1).card)
    (ha : A.card = p) (hmix : Mix A B) (hrot : Rot A B) (t : ZMod p)
    (ht : (fiber B t).card = 2) (hsingle : ∀ j ≠ t, (fiber B j).card = 1) : False := by
  classical
  have hp0 : p ≠ 0 := by omega
  let _ : NeZero (p * p) := ⟨Nat.mul_ne_zero hp0 hp0⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (m := p) (n := 2) (by decide) (by omega))
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have hnonempty (j : ZMod p) : (fiber B j).Nonempty := by
    apply Finset.card_pos.mp
    by_cases hj : j = t
    · subst j; omega
    · rw [hsingle j hj]; decide
  choose b hb using hnonempty
  have hbq (j : ZMod p) : q p (b j) = j := (mem_fiber.mp (hb j)).2
  have huniq (j : ZMod p) (hj : j ≠ t) (y : G p) (hy : y ∈ B)
      (hyq : q p y = j) : y = b j := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hsingle j hj)
    have hy' : y ∈ fiber B j := mem_fiber.mpr ⟨hy, hyq⟩
    have hb' := hb j
    rw [hz, Finset.mem_singleton] at hy' hb'
    exact hy'.trans hb'.symm
  let A₀ := fiber A 0
  let A₁ := fiber A 1
  let H := fiber (Finset.univ : Finset (G p)) 0
  have hAc : A₀.card + A₁.card = p := (two_card hsupp).trans ha
  let D (j : ZMod p) := b j - b (j - 1)
  let C (j : ZMod p) := A₁.image (· - D j)
  have hC (j : ZMod p) (hj : j ≠ t) (hj' : j - 1 ≠ t) : C j = H \ A₀ := by
    have hQ : q p (D j) = 1 := by
      dsimp only [D]
      rw [map_sub, hbq, hbq]
      ring
    have hCH : C j ⊆ H := by
      intro z hz
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hz
      exact mem_fiber.mpr ⟨Finset.mem_univ _, by rw [map_sub, (mem_fiber.mp ha').2, hQ, sub_self]⟩
    have hAH : A₀ ⊆ H := fun z hz => mem_fiber.mpr ⟨Finset.mem_univ _, (mem_fiber.mp hz).2⟩
    have hU : A₀ ∪ C j = H := by
      apply Finset.Subset.antisymm (Finset.union_subset hAH hCH)
      intro z hz
      have hqz := (mem_fiber.mp hz).2
      obtain ⟨a, ha', y, hy, hzy⟩ := hmix (z + b j)
      have hq := congrArg (q p) hzy
      rw [map_add, map_add, hqz, hbq, zero_add] at hq
      rw [Finset.mem_union]
      rcases hsupp a ha' with hq0 | hq1
      · have hyq : q p y = j := by simpa [hq0] using hq
        rw [huniq j hj y hy hyq] at hzy
        have haz : a = z := add_right_cancel hzy
        exact Or.inl (mem_fiber.mpr ⟨haz ▸ ha', haz ▸ hq0⟩)
      · have hyq : q p y = j - 1 := by rw [hq1] at hq; linear_combination hq
        rw [huniq (j - 1) hj' y hy hyq] at hzy
        refine Or.inr (Finset.mem_image.mpr ⟨a, mem_fiber.mpr ⟨ha', hq1⟩, ?_⟩)
        dsimp [D]
        linear_combination hzy
    have hCc : (C j).card = A₁.card := by
      apply Finset.card_image_of_injective
      intro x y hxy
      exact sub_left_inj.mp hxy
    have hI := Finset.card_union_add_card_inter A₀ (C j)
    rw [hU, row_card, hCc, hAc] at hI
    have hdis : Disjoint A₀ (C j) := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      omega
    ext z
    rw [Finset.mem_sdiff, ← hU, Finset.mem_union]
    constructor
    · exact fun hz => ⟨Or.inr hz, fun hz' => (Finset.disjoint_left.mp hdis) hz' hz⟩
    · rintro ⟨hz | hz, hn⟩
      · exact False.elim (hn hz)
      · exact hz
  have hD (i j : ZMod p) (hi : i ≠ t) (hi' : i - 1 ≠ t)
      (hj : j ≠ t) (hj' : j - 1 ≠ t) : D i = D j := by
    apply equal_of_translate_image A₁ ha1 (by dsimp [A₀] at hAc; omega)
    exact (hC i hi hi').trans (hC j hj hj').symm
  have h1' : t + 1 ≠ t := by intro e; exact one_ne_zero (by linear_combination e)
  have h2' : t + 2 ≠ t := by intro e; exact h2 (by linear_combination e)
  let d := D (t + 2)
  have hstep (j : ZMod p) (hj : j ≠ t) (hj' : j - 1 ≠ t) : D j = d := by
    exact hD j (t + 2) hj hj' h2' (by convert h1' using 1; ring)
  let f (j : ZMod p) := b j - b (j - 2)
  have hF (j : ZMod p) (h₀ : j ≠ t) (h₁ : j ≠ t + 1) (h₂ : j ≠ t + 2) :
      f j = d + d := by
    have h₁' : j - 1 ≠ t := by intro e; apply h₁; linear_combination e
    have h₂' : (j - 1) - 1 ≠ t := by intro e; apply h₂; linear_combination e
    have hₓ := hstep j h₀ h₁'
    have hᵧ := hstep (j - 1) h₁' h₂'
    have he : j - 1 - 1 = j - 2 := by ring
    dsimp [D] at hₓ hᵧ
    rw [he] at hᵧ
    dsimp [f]
    linear_combination hₓ + hᵧ
  obtain ⟨e, he, heb⟩ : ∃ e ∈ fiber B t, e ≠ b t := by
    by_contra! hh
    have hsub : fiber B t ⊆ {b t} := by
      intro z hz
      simp [hh z hz]
    have hc := Finset.card_le_card hsub
    rw [ht, Finset.card_singleton] at hc
    omega
  have hextra (x : G p) (hx : x ∈ fiber B t) : x = b t ∨ x = e := by
    have hsub : {b t, e} ⊆ fiber B t := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      exact hz.elim (· ▸ hb t) (· ▸ he)
    have hcard : ({b t, e} : Finset (G p)).card = (fiber B t).card := by
      rw [ht]
      simp [heb.symm]
    rw [← Finset.eq_of_subset_of_card_le hsub hcard.ge] at hx
    simpa using hx
  let vals : Finset (G p) := {d + d, f t, f (t + 1), f (t + 2), e - b (t - 2), b (t + 2) - e}
  have hvals : (fiber (Finset.univ : Finset (G p)) 2) ⊆ vals := by
    intro z hz
    have hzq := (mem_fiber.mp hz).2
    obtain ⟨x, hx, y, hy, hxy⟩ := second_row hp hsupp hrot hzq
    set j := q p x
    have hjy : q p y = j - 2 := by
      have hq := congrArg (q p) hxy
      rw [map_sub, hzq, ← show j = q p x from rfl] at hq
      linear_combination -hq
    have hmain (hx' : x = b j) (hy' : y = b (j - 2)) : z ∈ vals := by
      have hzf : z = f j := by rw [← hxy, hx', hy']
      by_cases h₀ : j = t
      · simp [vals, hzf, h₀]
      by_cases h₁ : j = t + 1
      · simp [vals, hzf, h₁]
      by_cases h₂ : j = t + 2
      · simp [vals, hzf, h₂]
      · simp [vals, hzf, hF j h₀ h₁ h₂]
    by_cases hxq : j = t
    · have hyq' : j - 2 ≠ t := by rw [hxq]; intro h; exact h2 (by linear_combination -h)
      have hy' := huniq (j - 2) hyq' y hy hjy
      have hxrow : x ∈ fiber B t := mem_fiber.mpr ⟨hx, hxq⟩
      rcases hextra x hxrow with hxb | hxe
      · exact hmain (by simpa [hxq] using hxb) hy'
      · simp [vals, ← hxy, hxe, hy', hxq]
    · have hx' := huniq j hxq x hx rfl
      by_cases hyq' : j - 2 = t
      · have hj' : j = t + 2 := by linear_combination hyq'
        have hyrow : y ∈ fiber B t := mem_fiber.mpr ⟨hy, hjy.trans hyq'⟩
        rcases hextra y hyrow with hyb | hye
        · exact hmain hx' (by simpa [hyq'] using hyb)
        · simp [vals, ← hxy, hx', hye, hj']
      · exact hmain hx' (huniq (j - 2) hyq' y hy hjy)
  have hcard : vals.card ≤ 6 := by
    dsimp only [vals]
    calc
      _ ≤ _ + 1 := Finset.card_insert_le _ _
      _ ≤ _ + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ _ + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
      _ ≤ _ + 1 + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ 6 := by
        have hc := Finset.card_insert_le (e - b (t - 2)) {b (t + 2) - e}
        simp only [Finset.card_singleton] at hc
        omega
  have hc := (Finset.card_le_card hvals).trans hcard
  rw [row_card] at hc
  omega

end Two020
