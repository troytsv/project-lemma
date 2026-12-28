module

public import Lemma039.Display
public import Lemma039.FiniteHall
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

open Finset
namespace LatinGrid

/-- The positive support of a matrix with equal positive line sums satisfies Hall. -/
private theorem binHall {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (M : ι → α → ℕ) {d : ℕ} (hd : 0 < d)
    (hr : ∀ i, ∑ x, M i x = d) (hc : ∀ x, ∑ i, M i x = d) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, 0 < M i (f i) := by
  let T (i : ι) := univ.filter (fun x => 0 < M i x)
  have hall (s : Finset ι) : s.card ≤ (s.biUnion T).card := by
    let u := s.biUnion T
    refine Nat.le_of_mul_le_mul_right ?_ hd
    calc
      s.card * d = ∑ i ∈ s, ∑ x ∈ u, M i x := by
        symm
        apply sum_const_nat
        intro i hi
        rw [← hr i]
        apply sum_subset (subset_univ u)
        intro x _ hx
        apply Nat.eq_zero_of_not_pos
        intro h
        exact hx (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ x, h⟩⟩)
      _ = ∑ x ∈ u, ∑ i ∈ s, M i x := sum_comm
      _ ≤ ∑ x ∈ u, ∑ i, M i x :=
        sum_le_sum fun _ _ => sum_le_sum_of_subset (subset_univ s)
      _ = u.card * d := sum_const_nat (fun x _ => hc x)
  obtain ⟨f, hf, ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  exact ⟨f, hf, fun i => (mem_filter.mp (ht i)).2⟩

variable {k n w : ℕ}

/-- A color must cover every saturated symbol. For rows {0,1} and {0,2},
taking 1 and 2 first would leave 0 twice in the last column.
Give each real edge weight `n-k`, and each dummy row the vector of deficits. -/
private theorem binTransversal (hkn : k < n) (hw : 0 < w)
    (S : Fin k → Finset (Fin n)) (hr : ∀ i, (S i).card = w)
    (hc : ∀ x, (univ.filter (fun i => x ∈ S i)).card ≤ w) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧ (∀ i, f i ∈ S i) ∧
      ∀ x, (univ.filter (fun i => x ∈ S i)).card = w → ∃ i, f i = x := by
  let load (x : Fin n) := (univ.filter (fun i => x ∈ S i)).card
  have mass : ∑ x, load x = k * w := by
    simp only [load, card_filter]
    rw [sum_comm]
    calc
      _ = (univ : Finset (Fin k)).card * w := by
        apply sum_const_nat
        intro i _
        rw [← card_filter, filter_mem_eq_of_subset (subset_univ (S i)), hr i]
      _ = k * w := by rw [card_univ, Fintype.card_fin]
  let M : (Fin k ⊕ Fin (n-k)) → Fin n → ℕ :=
    Sum.elim (fun i x => if x ∈ S i then n-k else 0) (fun _ x => w - load x)
  have rows : ∀ i, ∑ x, M i x = (n-k) * w := by
    rintro (i | j)
    · change (∑ x, if x ∈ S i then n-k else 0) = _
      rw [← sum_filter, filter_mem_eq_of_subset (subset_univ (S i)), sum_const,
        nsmul_eq_mul, hr i, Nat.cast_id, Nat.mul_comm]
    · change (∑ x, (w - load x)) = _
      rw [sum_tsub_distrib univ (f := fun _ : Fin n => w) (g := load)
        (fun x _ => hc x), mass, Nat.mul_sub_right_distrib]
      simp
  have cols (x : Fin n) : ∑ i, M i x = (n-k) * w := by
    rw [Fintype.sum_sum_type]
    change (∑ i, if x ∈ S i then n-k else 0) + (∑ _ : Fin (n-k), (w - load x)) = _
    rw [← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ,
      Fintype.card_fin]
    change load x * (n-k) + (n-k) * (w - load x) = _
    rw [Nat.mul_comm (load x), ← Nat.mul_add, Nat.add_sub_of_le (hc x)]
  obtain ⟨f, hf, hp⟩ := binHall M (Nat.mul_pos (Nat.sub_pos_of_lt hkn) hw) rows cols
  have onto : Function.Surjective f := by
    have hcard : Fintype.card (Fin k ⊕ Fin (n-k)) = Fintype.card (Fin n) := by
      simp only [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le hkn.le]
    exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩).2
  refine ⟨fun i => f (.inl i), hf.comp Sum.inl_injective, ?_, ?_⟩
  · intro i
    have h := hp (.inl i)
    change 0 < (if f (.inl i) ∈ S i then n-k else 0) at h
    by_contra hn
    rw [ite_eq_right hn] at h
    exact (Nat.lt_irrefl 0) h
  · intro x hx
    obtain ⟨i | j, he⟩ := onto x
    · exact ⟨i, he⟩
    · have h := hp (.inr j)
      change 0 < w - load (f (.inr j)) at h
      change load x = w at hx
      rw [he, hx, Nat.sub_self] at h
      exact False.elim ((Nat.lt_irrefl 0) h)

/-- Assign the symbols of each row bijectively to colors in a bin.
Each color then gives an injective column across the real rows. -/
theorem colorBin (hkn : k < n) (S : Fin k → Finset (Fin n))
    (hr : ∀ i, (S i).card = w)
    (hc : ∀ x, (univ.filter (fun i => x ∈ S i)).card ≤ w) :
    ∃ e : (i : Fin k) → (Fin w ≃ ↥(S i)),
      ∀ j, Function.Injective (fun i => (e i j).val) := by
  induction w generalizing S with
  | zero =>
    exact ⟨fun i => (Finset.equivFinOfCardEq (hr i)).symm, fun j => Fin.elim0 j⟩
  | succ w ih =>
    obtain ⟨f, hf, hm, hs⟩ := binTransversal hkn (Nat.succ_pos w) S hr hc
    let T (i : Fin k) := (S i).erase (f i)
    have tr (i : Fin k) : (T i).card = w := by
      change ((S i).erase (f i)).card = w
      rw [card_erase_of_mem (hm i), hr i, Nat.add_sub_cancel]
    have tc (x : Fin n) : (univ.filter (fun i => x ∈ T i)).card ≤ w := by
      let A := univ.filter (fun i => x ∈ S i)
      let B := univ.filter (fun i => x ∈ T i)
      have sub : B ⊆ A := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, (mem_erase.mp (mem_filter.mp hi).2).2⟩
      rcases (hc x).eq_or_lt with h | h
      · obtain ⟨i, hi⟩ := hs x h
        have ha : i ∈ A := mem_filter.mpr ⟨mem_univ _, hi ▸ hm i⟩
        have hb : i ∉ B := fun hb => (mem_erase.mp (mem_filter.mp hb).2).1 hi.symm
        have hlt : B.card < A.card := card_lt_card ⟨sub, fun rev => hb (rev ha)⟩
        exact Nat.le_of_lt_succ (hlt.trans_eq h)
      · exact Nat.le_of_lt_succ (lt_of_le_of_lt (card_le_card sub) h)
    obtain ⟨e, he⟩ := ih T tr tc
    let headSym (i : Fin k) : ↥(S i) := ⟨f i, hm i⟩
    let rest (i : Fin k) (j : Fin w) : ↥(S i) :=
      ⟨(e i j).val, (mem_erase.mp (e i j).property).2⟩
    let g (i : Fin k) : Fin (w+1) → ↥(S i) := Fin.cons (headSym i) (rest i)
    have bij (i : Fin k) : Function.Bijective (g i) := by
      apply (Fintype.bijective_iff_injective_and_card (g i)).mpr
      refine ⟨?_, by rw [Fintype.card_fin, Fintype.card_coe, hr i]⟩
      apply Fin.cons_injective_of_injective (x₀ := headSym i) (x := rest i)
      · rintro ⟨j, hj⟩
        exact (mem_erase.mp (e i j).property).1 (congrArg (fun y : ↥(S i) => y.val) hj)
      · intro j l h
        apply (e i).injective
        exact Subtype.ext (congrArg (fun y : ↥(S i) => y.val) h)
    refine ⟨fun i => Equiv.ofBijective (g i) (bij i), ?_⟩
    intro j
    change Function.Injective (fun i => (g i j).val)
    cases j using Fin.cases with
    | zero => simpa only [g, Fin.cons_zero, headSym] using hf
    | succ j => simpa only [g, Fin.cons_succ, rest] using he j

end LatinGrid
