module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Tactic

@[expose] public section

namespace DihedralSquare

open DihedralGroup

def IsDifferenceBasis {G : Type*} [Group G] (S : Finset G) : Prop :=
  ∀ g, ∃ x ∈ S, ∃ y ∈ S, x * y⁻¹ = g

private theorem balanced {a b p : ℕ} (hp : 0 < p)
    (hsum : a + b ≤ 2 * p) (hprod : p * p ≤ a * b) : a = p ∧ b = p := by
  have ha : (0 : ℤ) ≤ a := by positivity
  have hpi : (0 : ℤ) < p := by exact_mod_cast hp
  have hs : (a : ℤ) + b ≤ 2 * p := by exact_mod_cast hsum
  have hp' : (p : ℤ) * p ≤ (a : ℤ) * b := by exact_mod_cast hprod
  have hsq : ((a : ℤ) - p) * ((a : ℤ) - p) ≤ 0 := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hs)]
  have hzero : ((a : ℤ) - p) * ((a : ℤ) - p) = 0 :=
    le_antisymm hsq (mul_self_nonneg _)
  have heq : (a : ℤ) = p := sub_eq_zero.mp ((mul_eq_zero.mp hzero).elim id id)
  constructor
  · exact_mod_cast heq
  · have hpb : (p : ℤ) ≤ b := by
      by_contra! hnot
      have hlt := mul_lt_mul_of_pos_left hnot hpi
      rw [heq] at hp'
      exact (not_lt_of_ge hp') hlt
    have hbeq : (b : ℤ) = p := by omega
    exact_mod_cast hbeq

/-- Equality in the rotational/reflection counting bound forces a unique sum
decomposition of the cyclic square and same-part coverage of its differences. -/
theorem split_of_card_le {p : ℕ} (hp : 0 < p)
    {S : Finset (DihedralGroup (p*p))} (hS : IsDifferenceBasis S) (hc : S.card ≤ 2*p) :
    ∃ A B : Finset (ZMod (p*p)), A.card = p ∧ B.card = p ∧
      Function.Bijective (fun z : ↥A × ↥B => z.1.val + z.2.val) ∧
      ∀ d : ZMod (p*p),
        (∃ x ∈ A, ∃ y ∈ A, x-y=d) ∨ (∃ x ∈ B, ∃ y ∈ B, x-y=d) := by
  classical
  let _ : NeZero (p*p) := ⟨Nat.ne_of_gt (Nat.mul_pos hp hp)⟩
  let eA : ZMod (p*p) ↪ DihedralGroup (p*p) :=
    ⟨fun a => r (-a), fun _ _ h => neg_injective (r.inj h)⟩
  let eB : ZMod (p*p) ↪ DihedralGroup (p*p) := ⟨sr, fun _ _ h => sr.inj h⟩
  let A := S.preimage eA eA.injective.injOn
  let B := S.preimage eB eB.injective.injOn
  have memA (i : ZMod (p*p)) : i ∈ A ↔ r (-i) ∈ S := Finset.mem_preimage
  have memB (i : ZMod (p*p)) : i ∈ B ↔ sr i ∈ S := Finset.mem_preimage
  have rot {i : ZMod (p*p)} (hi : r i ∈ S) : -i ∈ A := (memA _).2 (by simpa using hi)
  have ref {i : ZMod (p*p)} (hi : sr i ∈ S) : i ∈ B := (memB _).2 hi
  have part : A.map eA ∪ B.map eB = S := by
    ext g
    simp only [Finset.mem_union, Finset.mem_map]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact (memA _).1 ha
      · exact (memB _).1 hb
    · intro hg
      cases g with
      | r i => exact Or.inl ⟨-i, rot hg, by change r (-(-i)) = r i; simp⟩
      | sr i => exact Or.inr ⟨i, ref hg, rfl⟩
  have disj : Disjoint (A.map eA) (B.map eB) := by
    rw [Finset.disjoint_left]
    intro g ha hb
    rcases Finset.mem_map.mp ha with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b, _, h⟩
    cases h
  have hsize : A.card + B.card ≤ 2*p := by
    rw [← part, Finset.card_union_of_disjoint disj, Finset.card_map, Finset.card_map] at hc
    exact hc
  let sum := fun z : ↥A × ↥B => z.1.val + z.2.val
  have onto : Function.Surjective sum := by
    intro d
    obtain ⟨x, hx, y, hy, hxy⟩ := hS (sr d)
    cases x with
    | r i =>
      cases y with
      | r j => simp at hxy
      | sr j =>
        refine ⟨(⟨-i, rot hx⟩, ⟨j, ref hy⟩), ?_⟩
        change -i + j = d
        have hh : j - i = d := sr.inj (by simpa only [inv_sr, r_mul_sr] using hxy)
        simpa [sub_eq_add_neg, add_comm] using hh
    | sr i =>
      cases y with
      | r j =>
        refine ⟨(⟨-j, rot hy⟩, ⟨i, ref hx⟩), ?_⟩
        change -j + i = d
        simpa only [add_comm] using sr.inj (by simpa only [inv_r, sr_mul_r] using hxy)
      | sr j => simp at hxy
  have hprod : p*p ≤ A.card * B.card := by
    simpa only [ZMod.card, Fintype.card_prod, Fintype.card_coe] using
      Fintype.card_le_of_surjective sum onto
  obtain ⟨ca, cb⟩ := balanced hp hsize hprod
  refine ⟨A, B, ca, cb, ?_, ?_⟩
  · apply (Fintype.bijective_iff_surjective_and_card sum).2
    exact ⟨onto, by simp [ca, cb, ZMod.card]⟩
  · intro d
    obtain ⟨x, hx, y, hy, hxy⟩ := hS (r d)
    cases x with
    | r i =>
      cases y with
      | r j =>
        refine Or.inl ⟨-j, rot hy, -i, rot hx, ?_⟩
        simpa [sub_eq_add_neg, add_comm] using r.inj (by simpa only [inv_r, r_mul_r] using hxy)
      | sr j => simp at hxy
    | sr i =>
      cases y with
      | r j => simp at hxy
      | sr j =>
        exact Or.inr ⟨j, ref hy, i, ref hx, r.inj (by simpa only [inv_sr, sr_mul_sr] using hxy)⟩

private def basis49 : Finset (DihedralGroup 49) :=
  {r 0, r 7, r 14, r 21, r 28, r 35, r 42,
    sr 0, sr 1, sr 2, sr 10, sr 39, sr 47, sr 34, sr 28}

private theorem basis49_covers :
    (basis49 ×ˢ basis49).image (fun z => z.1 * z.2⁻¹) = Finset.univ := by
  decide +kernel

theorem exists_differenceBasis_49 :
    ∃ S : Finset (DihedralGroup 49), S.card = 15 ∧ IsDifferenceBasis S := by
  refine ⟨basis49, by decide +kernel, ?_⟩
  intro g
  have hg : g ∈ (basis49 ×ˢ basis49).image (fun z => z.1 * z.2⁻¹) := by
    rw [basis49_covers]
    exact Finset.mem_univ _
  obtain ⟨⟨x,y⟩, hm, hxy⟩ := Finset.mem_image.mp hg
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
  exact ⟨x, hx, y, hy, hxy⟩

end DihedralSquare
