import SevenSharp

/-!
Four-uniform regular families. The degree may vary with the order.
We work with a family of distinct sets and count the actual minimum.
-/
namespace CriticalJoin.Uniform
open Finset Seven
set_option autoImplicit false
universe u

theorem regular_bound {α : Type u} [DecidableEq α] (W : Finset α)
    (F : Finset (Finset α)) {d : ℕ} (hd : 0 < d)
    (four : ∀ A ∈ F, A ⊆ W ∧ A.card = 4)
    (regular : ∀ p ∈ W, (F.filter fun A => p ∈ A).card = d) :
    7 * F.coveringNum W ≤ 3 * W.card := by
  have pos : (0 : ℝ) < d := by exact_mod_cast hd
  let x : Finset α → ℝ := fun _ => 1 / d
  have unit (p : α) (hp : p ∈ W) :
      ∑ A ∈ F.filter (fun A => p ∈ A), x A = 1 := by
    unfold x
    rw [sum_const, regular p hp, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_self pos.ne']
  have width (A : Finset α) (ha : A ∈ F) : (A ∩ W).card = 4 := by
    have h : A ∩ W = A := by
      ext p
      exact ⟨fun e => (mem_inter.mp e).1, fun e => mem_inter.mpr ⟨e, (four A ha).1 e⟩⟩
    rw [h, (four A ha).2]
  have mass : (W.card : ℝ) = 4 * ∑ A ∈ F, x A := by
    calc
      _ = ∑ _p ∈ W, (1 : ℝ) := by simp
      _ = ∑ p ∈ W, ∑ A ∈ F.filter (fun A => p ∈ A), x A :=
        sum_congr rfl fun p hp => (unit p hp).symm
      _ = ∑ A ∈ F, ((A ∩ W).card : ℝ) * x A :=
        Greedy.incidence_count F id W x
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun A ha => ?_
        rw [width A ha]
        norm_num
  have load : ∀ p ∈ W, 1 ≤ ∑ A ∈ F, if p ∈ id A then x A else 0 := by
    intro p hp
    rw [← sum_filter]
    exact (unit p hp).ge
  have b := cover_four (I := F) (F := id) (x := x)
    (fun _ _ => div_nonneg zero_le_one pos.le) load (fun A ha => (width A ha).le)
  rw [image_id] at b
  have h : 7 * (F.coveringNum W : ℝ) ≤ 3 * W.card := by linarith only [b,mass]
  exact_mod_cast h

/-- A point and a member of the family both have a copy number and a Fano label. -/
def tile (i : ℕ × Fin 7) : Finset (ℕ × Fin 7) :=
  ({i.1} : Finset ℕ) ×ˢ row i.2

theorem tile_injective : Function.Injective tile := by
  intro i j eq
  obtain ⟨p, _, hp⟩ := three i.2
  have test (a : Fin 7) (ha : a ∈ row i.2) : (i.1, a) ∈ tile j := by
    rw [← eq]
    exact mem_product.mpr ⟨mem_singleton_self _, ha⟩
  have first : i.1 = j.1 := mem_singleton.mp (mem_product.mp (test p hp)).1
  refine Prod.ext first ?_
  rcases different i.2 j.2 with h | ⟨a,ha,missing⟩
  · exact h
  · exact False.elim (missing (mem_product.mp (test a ha)).2)

theorem regular_copies (q : ℕ) :
    ∃ (W : Finset (ℕ × Fin 7)) (F : Finset (Finset (ℕ × Fin 7))),
      W = range q ×ˢ univ ∧ F = W.image tile ∧ W.card = 7*q ∧ F.card = 7*q ∧
      (∀ A ∈ F, A ⊆ W ∧ A.card = 4) ∧
      (∀ p ∈ W, (F.filter fun A => p ∈ A).card = 4) ∧
      F.coveringNum W = 3*q := by
  let W := range q ×ˢ (univ : Finset (Fin 7))
  let F := W.image tile
  have sizeW : W.card = 7*q := by
    rw [card_product, card_range, card_univ, Fintype.card_fin, mul_comm]
  have sizeF : F.card = 7*q := (card_image_of_injective W tile_injective).trans sizeW
  have four : ∀ A ∈ F, A ⊆ W ∧ A.card = 4 := by
    intro A hA
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
    constructor
    · intro a ha
      have same : a.1 = i.1 := mem_singleton.mp (mem_product.mp ha).1
      exact mem_product.mpr ⟨same.symm ▸ (mem_product.mp hi).1, mem_univ _⟩
    · unfold tile
      rw [card_product, card_singleton, Seven.size, one_mul]
  have regular : ∀ p ∈ W, (F.filter fun A => p ∈ A).card = 4 := by
    intro p hp
    have h : W.filter (fun i => p ∈ tile i) = tile p := by
      ext i
      simp only [W, tile, mem_filter, mem_product, mem_univ, and_true, mem_singleton]
      constructor
      · rintro ⟨_, he, h⟩
        exact ⟨he.symm, (symmetric p.2 i.2).mp h⟩
      · rintro ⟨he, h⟩
        exact ⟨he.symm ▸ (mem_product.mp hp).1, he.symm, (symmetric i.2 p.2).mp h⟩
    unfold F
    rw [filter_image, card_image_of_injective _ tile_injective, h]
    exact (four _ (mem_image_of_mem tile hp)).2
  refine ⟨W,F,rfl,rfl,sizeW,sizeF,four,regular,le_antisymm ?_ ?_⟩
  · have bound := regular_bound W F (by decide : 0 < 4) four regular
    omega
  · have hit : ∀ p ∈ W, ∃ i ∈ W, p ∈ tile i := by
      intro p hp
      obtain ⟨a, _, ha⟩ := three p.2
      exact ⟨(p.1,a), mem_product.mpr ⟨(mem_product.mp hp).1, mem_univ _⟩,
        mem_product.mpr ⟨mem_singleton_self _, (symmetric a p.2).mp ha⟩⟩
    obtain ⟨K, _, ck, covers⟩ := choose_ids hit
    let fibre (c : ℕ) := K.filter fun i => i.1 = c
    have per (c : ℕ) (hc : c ∈ range q) : 3 ≤ (fibre c).card := by
      apply need_three Prod.snd
      intro a
      obtain ⟨i,hi,hi'⟩ := covers (c,a) (mem_product.mpr ⟨hc,mem_univ _⟩)
      have he : c = i.1 := mem_singleton.mp (mem_product.mp hi').1
      exact ⟨i, mem_filter.mpr ⟨hi,he.symm⟩,
        (symmetric a i.2).mp (mem_product.mp hi').2⟩
    have dis : (range q : Set ℕ).PairwiseDisjoint fibre := by
      intro c _ d _ h
      exact disjoint_left.mpr fun i x y =>
        h ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
    calc
      3*q = ∑ _c ∈ range q, (3 : ℕ) := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ range q, (fibre c).card := sum_le_sum per
      _ = ((range q).biUnion fibre).card := (card_biUnion dis).symm
      _ ≤ K.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
      _ = F.coveringNum W := ck

/-- Each tail already has a maximum at the proposed limsup value. The ambient
set supplies arbitrarily many labels. No choice of extremizers by order is needed. -/
theorem regular_tail (N : ℕ) :
    IsGreatest {z : ℝ | ∃ (W : Finset (ℕ × Fin 7)) (F : Finset (Finset (ℕ × Fin 7))),
      N < W.card ∧ (∀ A ∈ F, A ⊆ W ∧ A.card = 4) ∧
      (∃ d : ℕ, 0 < d ∧ ∀ p ∈ W, (F.filter fun A => p ∈ A).card = d) ∧
      z = 4 * (F.coveringNum W : ℝ) / W.card} (12/7) := by
  constructor
  · obtain ⟨W,F,_,_,hw,_,four,reg,opt⟩ := regular_copies (N+1)
    have pos : 0 < W.card := by omega
    have nz : (W.card : ℝ) ≠ 0 := (show (0 : ℝ) < W.card by exact_mod_cast pos).ne'
    refine ⟨W,F,by omega,four,⟨4,by decide,reg⟩,?_⟩
    apply (eq_div_iff nz).mpr
    rw [hw,opt]
    push_cast
    ring
  · rintro z ⟨W,F,hw,four,⟨d,hd,reg⟩,rfl⟩
    have pos : (0 : ℝ) < W.card := by exact_mod_cast (show 0 < W.card by omega)
    have b : 7 * (F.coveringNum W : ℝ) ≤ 3 * W.card := by
      exact_mod_cast regular_bound W F hd four reg
    apply (div_le_iff₀ pos).mpr
    linarith only [b]

end CriticalJoin.Uniform
