import TTInteger

/-!
Literal forms of the printed assertions. In particular a maximum is an
input to the splitting lemma. The proof below follows the same shifts as
TTOpposite but uses induction to keep that particular maximum throughout.
-/

namespace TwoTests

open Finset PrimePowerSum

universe u h l

/-- Every largest qualifying set cancels all sums on the remaining positions.
Even the coefficient, with its sign, is preserved. -/
theorem identity_cancellation :
  ∀ {G : Type u} [AddCommGroup G] (p : ℕ) (N : ℕ) (b : Fin N → G) (T : Finset (Fin N)),
    (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff 0 ≠ 0 →
    (∀ V : Finset (Fin N),
      (∏ i ∈ V, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff 0 ≠ 0 →
      V.card ≤ T.card) →
    ∀ U ⊆ Finset.univ \ T,
      (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff (-(∑ i ∈ U, b i)) =
        (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff 0 ∧
      ∃ W ⊆ T, (∑ i ∈ W, b i) = -(∑ i ∈ U, b i) := by
  intro G instG p N b T ht hmax U hu
  have hd : Disjoint T U := disjoint_left.mpr fun _ hj hl => (mem_sdiff.mp (hu hl)).2 hj
  have hlarge : ∀ V : Finset (Fin N), T.card < V.card → tally p b V 0 = 0 := by
    intro V hv
    by_contra hn
    exact hv.not_ge (hmax V hn)
  have eq := shift_identity p b T U hd hlarge
  refine ⟨eq, realized p b T _ ?_⟩
  rw [eq]
  exact ht

/-- In a region where equal first sums determine equal second sums, an
annihilating factor would force *every* period of the first image to
annihilate the second image as well. Representatives never use i twice. -/
private theorem periods_of_vanishing {G : Type u} {L : Type l}
    [AddCommGroup G] [AddCommGroup L] {N : ℕ} (p : ℕ) (b : Fin N → G) (g : Fin N → L)
    (s : Finset (Fin N)) (i : Fin N) (hi : i ∉ s)
    (det : ∀ U ⊆ insert i s, ∀ V ⊆ insert i s, (∑ j ∈ U, b j) = ∑ j ∈ V, b j →
      (∑ j ∈ U, g j) = ∑ j ∈ V, g j)
    (x : G) (hx : tally p b s x ≠ 0)
    (hz : ∀ z : G, tally p b (insert i s) z = 0) :
    ∀ m : ℕ, m • b i = 0 → m • g i = 0 := by
  have inv (z : G) : tally p b s (z + b i) = tally p b s z := by
    have he := hz (z + b i)
    rw [tally_insert p b hi, add_sub_cancel_right] at he
    exact (sub_eq_zero.mp he).symm
  have rep (k : ℕ) : ∃ U ⊆ s, (∑ j ∈ U, b j) = x + k • b i := by
    apply realized p b s
    induction k with
    | zero => simpa only [zero_smul, add_zero] using hx
    | succ k ih => rwa [succ_nsmul, ← add_assoc, inv]
  obtain ⟨W, hw, hwx⟩ := realized p b s _ hx
  have sub : s ⊆ insert i s := subset_insert _ _
  have step (k : ℕ) : ∀ U ⊆ s, (∑ j ∈ U, b j) = x + k • b i →
      (∑ j ∈ U, g j) = (∑ j ∈ W, g j) + k • g i := by
    induction k with
    | zero =>
      intro U hu hb
      rw [zero_smul, add_zero] at hb ⊢
      exact det U (hu.trans sub) W (hw.trans sub) (hb.trans hwx.symm)
    | succ k ih =>
      intro U hu hb
      obtain ⟨V, hv, hbv⟩ := rep k
      have hin : i ∉ V := fun hmem => hi (hv hmem)
      have he : (∑ j ∈ U, b j) = ∑ j ∈ insert i V, b j := by
        rw [hb, sum_insert hin, hbv, succ_nsmul, add_comm (b i), add_assoc]
      rw [det U (hu.trans sub) (insert i V) (insert_subset (mem_insert_self _ _) (hv.trans sub)) he,
          sum_insert hin, ih V hv hbv, succ_nsmul, add_comm (g i), add_assoc]
  intro m hm
  have back := step m W hw (by rw [hm, add_zero, hwx])
  exact add_left_cancel (back.symm.trans (add_zero _).symm)

/-- Both products survive for the prescribed maximum, without surjectivity. -/
theorem split_at_maximum :
  ∀ {J : Type u} [Fintype J] {H : Type h} {L : Type l}
    [AddCommGroup H] [AddCommGroup L] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ) (A : H →+ ((j : J) → ZMod (p ^ a j))) (B : H →+ L),
    (∀ z : H, p • B z = 0 → A z = 0) →
    ∀ {N : ℕ} (x : Fin N → H), (∀ i, A (x i) ≠ 0) →
    (¬ ∃ S : Finset (Fin N), S.Nonempty ∧
      A (∑ i ∈ S, x i) = 0 ∧ B (∑ i ∈ S, x i) ≠ 0) →
    ∀ T : Finset (Fin N),
      (∏ i ∈ T, (AddMonoidAlgebra.single (A (x i)) (1 : ZMod p) - 1)).coeff 0 ≠ 0 →
      (∀ V : Finset (Fin N),
        (∏ i ∈ V, (AddMonoidAlgebra.single (A (x i)) (1 : ZMod p) - 1)).coeff 0 ≠ 0 →
        V.card ≤ T.card) →
      (∏ i ∈ T, (AddMonoidAlgebra.single (A (x i)) (1 : ZMod p) - 1)) ≠ 0 ∧
      (∏ i ∈ Finset.univ \ T, (AddMonoidAlgebra.single (A (x i)) (1 : ZMod p) - 1)) ≠ 0 := by
  intro J instJ H L instH instL p hp a A B hk N x hx hbad T ht hmax
  let b := fun i => A (x i)
  let g := fun i => B (x i)
  let R := univ \ T
  have det : ∀ U ⊆ R, ∀ V ⊆ R, (∑ j ∈ U, b j) = ∑ j ∈ V, b j →
      (∑ j ∈ U, g j) = ∑ j ∈ V, g j := by
    intro U hu V hv he
    obtain ⟨_, W, hw, hwx⟩ := identity_cancellation p N b T ht hmax U hu
    have kill (D : Finset (Fin N)) (hd : D ⊆ R)
        (hdx : (∑ j ∈ D, b j) = ∑ j ∈ U, b j) :
        (∑ j ∈ D, g j) + ∑ j ∈ W, g j = 0 := by
      have hdis : Disjoint D W := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hd h1)).2 (hw h2)
      rw [← sum_union hdis]
      by_cases hn : (D ∪ W).Nonempty
      · by_contra hne
        apply hbad
        refine ⟨D ∪ W, hn, ?_, by rwa [map_sum]⟩
        rw [map_sum, sum_union hdis]
        change (∑ j ∈ D, b j) + ∑ j ∈ W, b j = 0
        rw [hdx, hwx, add_neg_cancel]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn, sum_empty]
    exact add_right_cancel ((kill U hu rfl).trans (kill V hv he.symm).symm)
  have live : ∀ s ⊆ R, ∃ y, tally p b s y ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨0, ?_⟩
      let : Fact p.Prime := ⟨hp⟩
      simp [tally, factors]
    | @insert i s hi ih =>
      intro hs
      obtain ⟨y, hy⟩ := ih ((subset_insert _ _).trans hs)
      by_contra hnone
      have hz : ∀ z, tally p b (insert i s) z = 0 := by
        intro z
        by_contra hne
        exact hnone ⟨z, hne⟩
      have period := periods_of_vanishing p b g s i hi
        (fun U hu V hv => det U (hu.trans hs) V (hv.trans hs)) y hy hz
      have descend : ∀ r : ℕ, p ^ r • A (x i) = 0 → A (x i) = 0 := by
        intro r
        induction r with
        | zero =>
          intro he
          simpa only [pow_zero, one_smul] using he
        | succ r ihr =>
          intro hkill
          have hg : p ^ (r + 1) • B (x i) = 0 := period _ hkill
          apply ihr
          rw [← A.map_nsmul]
          apply hk
          rw [B.map_nsmul]
          rwa [pow_succ', mul_smul] at hg
      apply hx i
      apply descend (∑ j, a j)
      funext j
      have hd : p ^ a j ∣ p ^ ∑ k, a k :=
        pow_dvd_pow p (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ j))
      change p ^ (∑ k, a k) • A (x i) j = 0
      rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]
  obtain ⟨z, hz⟩ := live R Subset.rfl
  change factors p b T ≠ 0 ∧ factors p b R ≠ 0
  have hn : tally p b T 0 ≠ 0 := ht
  exact ⟨fun he => hn (by simp [tally, he]), fun he => hz (by simp [tally, he])⟩

/-- Restrict first. The empty selection needs no coordinate, and nothing
is assumed about terms outside the selected set. -/
theorem selected_cost :
  ∀ {J : Type u} [Fintype J] [DecidableEq J] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ) (N : ℕ) (b : Fin N → (j : J) → ZMod (p ^ a j))
      (v : Fin N → J → ℕ) (T : Finset (Fin N)),
      (∀ i ∈ T, ∀ j, ∃ c : ZMod (p ^ a j), b i j = (p ^ v i j) • c) →
      (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)) ≠ 0 →
      ∃ f : ↥T → J, ∀ j,
        (∑ i ∈ Finset.univ.filter (fun i : ↥T => f i = j), p ^ v i.val j) ≤ p ^ a j - 1 := by
  intro J instJ deq p hp a N b v T hd hprod
  let e : Fin (Fintype.card ↥T) ≃ ↥T := (Fintype.equivFin ↥T).symm
  let y := fun i => b (e i).val
  let w := fun i => v (e i).val
  have hn : ∀ i, y i ≠ 0 := by
    intro i hi
    apply hprod
    refine Finset.prod_eq_zero (e i).property ?_
    change AddMonoidAlgebra.single (y i) (1 : ZMod p) - 1 = 0
    rw [hi, ← AddMonoidAlgebra.one_def, sub_self]
  have heq : (∏ i, (AddMonoidAlgebra.single (y i) (1 : ZMod p) - 1)) =
      ∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1) := by
    refine prod_bij (fun i _ => (e i).val) (fun i _ => (e i).property)
      (fun _ _ _ _ he => e.injective (Subtype.ext he)) ?_ (fun _ _ => rfl)
    intro i hi
    exact ⟨e.symm ⟨i, hi⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
  obtain ⟨f, hf⟩ := one_side p hp a _ y w univ hn
    (fun i => hd _ (e i).property) (by rwa [heq])
  refine ⟨fun i => f (e.symm i), ?_⟩
  intro j
  refine le_trans (le_of_eq ?_) (hf j)
  refine sum_bij (fun i _ => e.symm i) ?_ (fun _ _ _ _ he => e.symm.injective he) ?_ ?_
  · exact fun _ hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro i hi
    refine ⟨e i, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.symm_apply_apply i⟩
    change f (e.symm (e i)) = j
    rw [e.symm_apply_apply]
    exact (mem_filter.mp hi).2
  · intro i _
    dsimp only [w]
    rw [e.apply_symm_apply]

/-- The article phrases the positional equivalence as existence of an
avoiding sequence, with no term repeated unless there are distinct positions. -/
theorem avoiding_iff :
  ∀ {J : Type u} [Fintype J] [DecidableEq J] {H : Type h} {L : Type l}
    [AddCommGroup H] [AddCommGroup L] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ) (N : ℕ) (A : H →+ ((j : J) → ZMod (p ^ a j))) (B : H →+ L),
      Function.Surjective A → (∀ z : H, p • B z = 0 → A z = 0) →
      ∀ v : Fin N → J → ℕ,
      ((∃ x : Fin N → H, (∀ i, A (x i) ≠ 0) ∧
        (∀ i j, ∃ c : ZMod (p ^ a j), A (x i) j = (p ^ v i j) • c) ∧
        ¬ ∃ S : Finset (Fin N), S.Nonempty ∧
          A (∑ i ∈ S, x i) = 0 ∧ B (∑ i ∈ S, x i) ≠ 0) ↔
       ∃ (T : Finset (Fin N)) (f : Fin N → J), ∀ j,
         (∑ i ∈ T.filter (fun i => f i = j), p ^ v i j) ≤ p ^ a j - 1 ∧
         (∑ i ∈ (Finset.univ \ T).filter (fun i => f i = j), p ^ v i j) ≤ p ^ a j - 1) := by
  intro J instJ deq H L instH instL p hp a N A B ha hk v
  have test := positions p hp a N A B ha hk v
  constructor
  · rintro ⟨x, hx, hv, bad⟩
    by_contra hnone
    exact bad (test.mpr hnone x hx hv)
  · intro fit
    by_contra hnone
    refine test.mp ?_ fit
    intro x hx hv
    by_contra bad
    exact hnone ⟨x, hx, hv, bad⟩

/-- The least positive length, also for empty index sets or zero exponents. -/
theorem mixed_least :
  ∀ {J : Type u} [Fintype J] (p : ℕ), p.Prime →
    ∀ a : J → ℕ, IsLeast {N : ℕ | 0 < N ∧ (∀ x : Fin N → J → ℤ,
      (∀ i, ∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ∣ x i j)) →
      ∃ S : Finset (Fin N), S.Nonempty ∧
        (∀ j, ((p ^ a j : ℕ) : ℤ) ∣ ∑ i ∈ S, x i j) ∧
        (∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ^ 2 ∣ ∑ i ∈ S, x i j)))}
      (2 * (∑ j, (p ^ a j - 1)) + 1) := by
  intro J instJ p hp a
  refine ⟨⟨Nat.succ_pos _, (mixed_squares p hp a _).mpr le_rfl⟩, ?_⟩
  intro N hn
  exact (mixed_squares p hp a N).mp hn.2

end TwoTests
