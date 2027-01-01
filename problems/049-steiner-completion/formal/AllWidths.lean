import Gluing

/-!
The only recursive calls fix one more point and strictly reduce the
number of block units. No divisibility above that number is required.
-/

namespace SimpleLeave

open Finset

universe u

variable {α : Type u} [DecidableEq α] {V A I : Finset α}
  {k t m d : ℕ} {E : Family α} {x : α}

def Checks (V A : Finset α) (k t m : ℕ) (E : Family α) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ m → ∀ I ∈ faces V A i,
    (k - i).choose (t - i) ∣ load E I

theorem load_star (hx : x ∈ I) : load (star E x) I = load E I := by
  unfold load star
  apply congrArg Finset.card
  ext T
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 hx⟩, h.2⟩⟩

theorem load_insert (he : E ⊆ faces V A t) (x : α) :
    load E (insert x A) = (star E x).card := by
  unfold load star
  apply congrArg Finset.card
  ext T
  simp only [mem_filter, insert_subset_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩,
    fun h => ⟨h.1, h.2, (mem_faces.mp (he h.1)).2.1⟩⟩

theorem Checks.child (checks : Checks V A (k + 1) (t + 1) m E)
    (hx : x ∉ A) (hd : d < m) :
    Checks V (insert x A) k t d (star E x) := by
  intro i _ hi I hI
  obtain ⟨hf, hin⟩ := (next_face hx).mp hI
  have ch := checks (i + 1) (by omega) (by omega) I hf
  rw [show k + 1 - (i + 1) = k - i by omega,
      show t + 1 - (i + 1) = t - i by omega] at ch
  rw [load_star hin]
  exact ch

/-- In a problem of strength t the lists containing at most t - 2 blocks
can be compared directly. This includes a boundary input with no
point of degree t - 1 in block units. -/
private theorem short_lists (V : Finset α) (m : ℕ) :
    ∀ (A : Finset α) (k t : ℕ) (E : Family α),
    A ⊆ V → t ≤ k → m ≤ t → (0 < m → 2 ≤ t) → E ⊆ faces V A t → E.card = m * k.choose t →
    Checks V A k t (min m (t - 1)) E →
    (m = t → ∀ x ∈ V \ A, (star E x).card ≠ (t - 1) * (k - 1).choose (t - 1)) →
    ∃ C, Solves V A k t m E C := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro A k t E hA ht hm nontrivial he mass checks stop
    by_cases z : m = 0
    · have empty : E = ∅ := card_eq_zero.mp (by rw [mass, z, Nat.zero_mul])
      subst E
      refine ⟨∅, empty_subset _, ?_, ?_⟩
      · simp [z]
      · intro T _
        simp [load]
    have low := nontrivial (by omega)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    refine assemble (k := s) (t := r) (m := m) hA (by omega) (by omega)
      he mass ?_
    intro x hx small
    obtain ⟨hxV, hxA⟩ := mem_sdiff.mp hx
    have hI : insert x A ∈ faces V A 1 :=
      mem_faces.mpr ⟨insert_subset_iff.mpr ⟨hxV, hA⟩, subset_insert _ _,
        card_insert_of_notMem hxA⟩
    have dv := checks 1 (by omega) (by omega) _ hI
    rw [load_insert he, Nat.succ_sub_one, Nat.succ_sub_one] at dv
    obtain ⟨d, hd⟩ := dv
    rw [Nat.mul_comm] at hd
    have less : d < m := Nat.lt_of_mul_lt_mul_right (hd.symm.trans_lt small)
    have below : d < r := by
      by_contra bad
      have eq : d = r := by omega
      apply stop (by omega) x hx
      rw [Nat.succ_sub_one, Nat.succ_sub_one]
      exact hd.trans (by rw [eq])
    have link : star E x ⊆ faces V (insert x A) r := by
      intro T hT
      obtain ⟨hin, hxt⟩ := mem_filter.mp hT
      exact (next_face hxA).mpr ⟨he hin, hxt⟩
    obtain ⟨X, sol⟩ := ih d less (insert x A) s r (star E x)
      (insert_subset_iff.mpr ⟨hxV, hA⟩) (by omega) below.le (fun _ => by omega) link hd
      (checks.child hxA (by omega)) (fun _ => by omega)
    refine ⟨X, ?_, ?_, ?_, ?_⟩
    · rw [sol.size]
      exact below
    · rw [sol.size]
      exact hd
    · intro B hB
      exact (next_face hxA).mp (sol.blocks hB)
    · intro T hT hxT
      have e : T ∈ E ↔ T ∈ star E x :=
        ⟨fun h => mem_filter.mpr ⟨h, hxT⟩, fun h => (mem_filter.mp h).1⟩
      exact e.trans (sol.hit ((next_face hxA).mpr ⟨hT, hxT⟩))

theorem anchored (V : Finset α) (m : ℕ) (A : Finset α) (k t : ℕ) (E : Family α)
    (ha : A ⊆ V) (hk : t ≤ k) (hm : m < t) (he : E ⊆ faces V A t)
    (mass : E.card = m * k.choose t) (checks : Checks V A k t m E) :
    ∃ C, Solves V A k t m E C := by
  refine short_lists V m A k t E ha hk hm.le (fun _ => by omega) he mass ?_ (fun _ => by omega)
  rwa [min_eq_left (show m ≤ t - 1 by omega)]

/-- Without a critical point all the lists are short. -/
theorem no_critical (ha : A ⊆ V) (ht : 2 ≤ t) (hk : t < k)
    (he : E ⊆ faces V A t) (mass : E.card = t * k.choose t)
    (checks : Checks V A k t (t - 1) E)
    (none : ∀ x ∈ V \ A, (star E x).card ≠ (t - 1) * (k - 1).choose (t - 1)) :
    ∃! C, Solves V A k t t E C := by
  have c : Checks V A k t (min t (t - 1)) E := by rwa [min_eq_right (Nat.sub_le t 1)]
  obtain ⟨C, s⟩ := short_lists V t A k t E ha hk.le (le_refl _) (fun _ => ht)
    he mass c (fun _ => none)
  exact ⟨C, s, fun _ h => unique hk.le (le_refl _) h s⟩

private theorem unmarked {T : Finset α} :
    T ∈ faces V ∅ t ↔ T ⊆ V ∧ T.card = t := by
  simp [mem_faces]

/-- The physical statement. Blocks and rows are unordered finite sets of
original labels. The output records all multiplicities, including zero. -/
theorem all_widths (V : Finset α) (t k m : ℕ) (E : Finset (Finset α))
    (ht : t < k) (hm : m < t)
    (rows : ∀ T ∈ E, T ⊆ V ∧ T.card = t)
    (mass : E.card = m * k.choose t)
    (check : ∀ I : Finset α, I ⊆ V → 1 ≤ I.card → I.card ≤ m →
      (k - I.card).choose (t - I.card) ∣ (E.filter (fun T => I ⊆ T)).card) :
    ∃! C : Finset (Finset α), C.card = m ∧ (∀ B ∈ C, B ⊆ V ∧ B.card = k) ∧
      ∀ T : Finset α, T ⊆ V → T.card = t →
        (C.filter (fun B => T ⊆ B)).card = if T ∈ E then 1 else 0 := by
  have he : E ⊆ faces V ∅ t := fun T hT => unmarked.mpr (rows T hT)
  have hdiv : Checks V ∅ k t m E := by
    intro i hi hi' I hI
    obtain ⟨hin, hc⟩ := unmarked.mp hI
    subst i
    exact check I hin hi hi'
  obtain ⟨C, s⟩ := anchored V m ∅ k t E (empty_subset _) ht.le hm he mass hdiv
  refine ⟨C, ⟨s.size, fun B hB => unmarked.mp (s.blocks hB),
    fun T hin hc => s.rows T (unmarked.mpr ⟨hin, hc⟩)⟩, ?_⟩
  rintro D ⟨size, blocks, count⟩
  refine unique ht.le hm.le (C := D) ?_ s
  refine ⟨fun B hB => unmarked.mpr (blocks B hB), size, ?_⟩
  intro T hT
  obtain ⟨hin, hc⟩ := unmarked.mp hT
  exact count T hin hc

end SimpleLeave
