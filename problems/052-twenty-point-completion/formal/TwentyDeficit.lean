import TwentyCap

/-!
A packing one row short of forty on the original twenty labels.
The last condition is an intersection test against a specific six-set.
No parity or group structure is assumed.
-/

namespace Twenty

open Finset

/- For a link missing one other point, use a single linear estimate
   on the eighteen remaining points. It rules out all of 10, 11, 12. -/
private theorem short_price (d : ℕ) (hd : d ≤ 4) :
    d * 13 ≤ d * (d - 1) * 3 + 21 := by
  have small : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases small with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem short_endpoints {b n : ℕ} (cap : b ≤ 12)
    (low : b * 5 * 13 ≤ n * 3 + 18 * 21) (high : n ≤ b * (b - 1)) :
    b ≤ 9 := by
  by_contra bad
  have choices : b = 10 ∨ b = 11 ∨ b = 12 := by omega
  rcases choices with rfl | rfl | rfl <;> omega

/-- At most nine rows can pass through x while all avoiding z. -/
theorem short_link {C : Family} (h : Packing C) {z : Fin 20}
    (miss : ∀ B ∈ C, z ∉ B) (x : Fin 20) (ne : z ≠ x) :
    (through C x).card ≤ 9 := by
  let S := through C x
  let V := (other x).erase z
  let d (y : Fin 20) := (through S y).card
  let w (y : Fin 20) := d y * (d y - 1)
  have hz : z ∈ other x := mem_erase.mpr ⟨ne, mem_univ z⟩
  have size : V.card = 18 := by
    change ((other x).erase z).card = 18
    rw [card_erase_of_mem hz, card_other]
  have dz : d z = 0 := by
    change (S.filter (fun B => z ∈ B)).card = 0
    exact card_filter_eq_zero_iff.mpr (fun B hb => miss B (mem_through.mp hb).1)
  have wz : w z = 0 := by
    change d z * (d z - 1) = 0
    rw [dz, Nat.zero_mul]
  have mass : (∑ y ∈ V, d y) = S.card * 5 :=
    (sum_erase (other x) (f := d) (a := z) dz).trans (link_mass h x)
  have visits : ∀ B ∈ S, (∑ D ∈ S.erase B, extra x B D) ≤ S.card - 1 := by
    intro B hb
    have one : ∀ D ∈ S.erase B, extra x B D ≤ 1 := by
      intro D hd
      obtain ⟨bc, bx⟩ := mem_through.mp hb
      obtain ⟨diff, ds⟩ := mem_erase.mp hd
      obtain ⟨dc, dx⟩ := mem_through.mp ds
      have sm := h.2 B bc D dc diff.symm
      have e := extra_add bx dx
      omega
    have t := sum_le_sum one
    rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_one, card_erase_of_mem hb] at t
    exact t
  have high : (∑ y ∈ V, w y) ≤ S.card * (S.card - 1) := by
    calc
      _ = ∑ y ∈ other x, w y := sum_erase (other x) (f := w) (a := z) wz
      _ = ∑ B ∈ S, ∑ D ∈ S.erase B, extra x B D := ordered S x
      _ ≤ ∑ _ ∈ S, (S.card - 1) := sum_le_sum visits
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]
  have pointwise : ∀ y ∈ V, d y * 13 ≤ w y * 3 + 21 :=
    fun y hy => short_price (d y) (pair_bound h x y (mem_erase.mp hy).2)
  have scale (f : Fin 20 → ℕ) (k : ℕ) :
      (∑ y ∈ V, f y * k) = (∑ y ∈ V, f y) * k := by
    simpa only [Nat.nsmul_eq_mul] using sum_nsmul_assoc V f k
  have low := sum_le_sum pointwise
  rw [scale d 13, mass, sum_add_distrib, scale w 3, sum_const,
    Nat.nsmul_eq_mul, size] at low
  exact short_endpoints (link h x).1 low high

/-- Deleting the rows through any one label leaves at most 28 rows. -/
theorem deletion_bound {C : Family} (h : Packing C) (z : Fin 20) :
    (C.filter (fun B => z ∉ B)).card ≤ 28 := by
  let D := C.filter (fun B => z ∉ B)
  have sub : D ⊆ C := filter_subset _ _
  have miss : ∀ B ∈ D, z ∉ B := fun _ hb => (mem_filter.mp hb).2
  have hd : Packing D :=
    ⟨fun B hb => h.1 B (sub hb), fun B hb E he => h.2 B (sub hb) E (sub he)⟩
  have cap : ∀ x ∈ other z, (through D x).card ≤ 9 :=
    fun x hx => short_link hd miss x (mem_erase.mp hx).1.symm
  have zero : (through D z).card = 0 := card_filter_eq_zero_iff.mpr miss
  have mass : (∑ x ∈ other z, (through D x).card) = D.card * 6 :=
    (sum_erase (univ : Row) (f := fun x => (through D x).card) (a := z) zero).trans
      (total_degree hd)
  have t := sum_le_sum cap
  rw [mass, sum_const, Nat.nsmul_eq_mul, card_other] at t
  change D.card ≤ 28
  omega

theorem degree_range {C : Family} (h : Packing C) (n : C.card = 39) (x : Fin 20) :
    11 ≤ (through C x).card ∧ (through C x).card ≤ 12 := by
  have parts : (through C x).card + (C.filter (fun B => x ∉ B)).card = C.card :=
    card_filter_add_card_filter_not (s := C) (fun B => x ∈ B)
  have t := deletion_bound h x
  refine ⟨?_, (link h x).1⟩
  omega

/-- The labels used exactly eleven times, computed from C alone. -/
def deficient (C : Family) : Row :=
  univ.filter (fun x => (through C x).card = 11)

theorem mem_deficient {C : Family} {x : Fin 20} :
    x ∈ deficient C ↔ (through C x).card = 11 := by
  simp only [deficient, mem_filter, mem_univ, true_and]

theorem deficient_card {C : Family} (h : Packing C) (n : C.card = 39) :
    (deficient C).card = 6 := by
  have each : ∀ x ∈ (univ : Row),
      (through C x).card + (if (through C x).card = 11 then (1 : ℕ) else 0) = 12 := by
    intro x _
    obtain ⟨lo, hi⟩ := degree_range h n x
    split <;> omega
  have t := sum_congr rfl each
  rw [sum_add_distrib, total_degree h, n, ← sum_filter, sum_const, sum_const,
    Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, card_univ, Fintype.card_fin] at t
  unfold deficient
  omega

theorem degree_cases {C : Family} (h : Packing C) (n : C.card = 39) (x : Fin 20) :
    (through C x).card = 11 ∨ (through C x).card = 12 := by
  obtain ⟨lo, hi⟩ := degree_range h n x
  omega

/-- The complementary fourteen labels, in the original coordinates. -/
theorem full_filter_card {C : Family} (h : Packing C) (n : C.card = 39) :
    ((univ : Row).filter (fun x => (through C x).card = 12)).card = 14 := by
  have rest : (univ : Row).filter (fun x => ¬ (through C x).card = 11) =
      (univ : Row).filter (fun x => (through C x).card = 12) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    rcases degree_cases h n x with e | e <;> rw [e] <;> decide
  have part := card_filter_add_card_filter_not (s := (univ : Row))
    (fun x => (through C x).card = 11)
  rw [rest, card_univ, Fintype.card_fin] at part
  have six := deficient_card h n
  unfold deficient at six
  omega

/-- Any genuine additional row uses only labels below capacity. -/
theorem only_addition {C : Family} (h : Packing C) (n : C.card = 39)
    {A : Row} (fresh : A ∉ C) (ok : Packing (insert A C)) :
    A = deficient C := by
  have sub : A ⊆ deficient C := by
    intro x hx
    have notOld : A ∉ through C x := fun u => fresh (mem_through.mp u).1
    have add : through (insert A C) x = insert A (through C x) := by
      unfold through
      rw [filter_insert, ite_eq_left hx]
    have cap := (link ok x).1
    rw [add, card_insert_of_notMem notOld] at cap
    have low := (degree_range h n x).1
    exact mem_deficient.mpr (by omega)
  refine eq_of_subset_of_card_le sub (le_of_eq ?_)
  rw [deficient_card h n, ok.1 A (mem_insert_self A C)]

private theorem insert_compatible {C : Family} (h : Packing C) {A : Row}
    (size : A.card = 6) (fits : ∀ B ∈ C, (A ∩ B).card ≤ 2) :
    A ∉ C ∧ Packing (insert A C) := by
  have fresh : A ∉ C := by
    intro ha
    have t := fits A ha
    rw [inter_self, size] at t
    omega
  refine ⟨fresh, ?_, ?_⟩
  · intro B hb
    rcases mem_insert.mp hb with e | bc
    · subst B
      exact size
    · exact h.1 B bc
  · intro B hb D hd diff
    rcases mem_insert.mp hb with e | bc
    · subst B
      rcases mem_insert.mp hd with eq | dc
      · exact (diff eq.symm).elim
      · exact fits D dc
    · rcases mem_insert.mp hd with e | dc
      · subst D
        rw [inter_comm]
        exact fits B bc
      · exact h.2 B bc D dc diff

/-- A test of a proposed new row on the given labels. -/
theorem addition_iff {C : Family} (h : Packing C) (n : C.card = 39) (A : Row) :
    (A ∉ C ∧ Packing (insert A C)) ↔
      A = deficient C ∧ ∀ B ∈ C, (deficient C ∩ B).card ≤ 2 := by
  constructor
  · rintro ⟨fresh, ok⟩
    have e := only_addition h n fresh ok
    refine ⟨e, ?_⟩
    intro B hb
    rw [← e]
    have diff : A ≠ B := fun eq => fresh (eq.symm ▸ hb)
    exact ok.2 A (mem_insert_self A C) B (mem_insert_of_mem hb) diff
  · rintro ⟨e, fits⟩
    subst A
    exact insert_compatible h (deficient_card h n) fits

theorem unique_addition_iff {C : Family} (h : Packing C) (n : C.card = 39) :
    (∃! A : Row, A ∉ C ∧ Packing (insert A C)) ↔
      ∀ B ∈ C, (deficient C ∩ B).card ≤ 2 := by
  constructor
  · rintro ⟨A, ok, _⟩
    exact ((addition_iff h n A).mp ok).2
  · intro fits
    exact ⟨deficient C, (addition_iff h n _).mpr ⟨rfl, fits⟩,
      fun A ok => ((addition_iff h n A).mp ok).1⟩

/-- The same test for a whole candidate family, without specifying an added row. -/
theorem completion_iff {C : Family} (h : Packing C) (n : C.card = 39) (D : Family) :
    (C ⊆ D ∧ Opt D) ↔
      D = insert (deficient C) C ∧ ∀ B ∈ C, (deficient C ∩ B).card ≤ 2 := by
  constructor
  · rintro ⟨sub, opt⟩
    have more : ¬ D ⊆ C := by
      intro rev
      have t := card_le_card rev
      rw [opt.1, n] at t
      omega
    obtain ⟨A, ad, fresh⟩ := Finset.not_subset.mp more
    have e : insert A C = D := by
      refine eq_of_subset_of_card_le (insert_subset ad sub) (le_of_eq ?_)
      rw [opt.1, card_insert_of_notMem fresh, n]
    have ok : Packing (insert A C) := by
      rw [e]
      exact opt.2
    obtain ⟨ea, fits⟩ := (addition_iff h n A).mp ⟨fresh, ok⟩
    exact ⟨e.symm.trans (congrArg (fun B : Row => insert B C) ea), fits⟩
  · rintro ⟨e, fits⟩
    obtain ⟨fresh, ok⟩ := (addition_iff h n (deficient C)).mpr ⟨rfl, fits⟩
    subst D
    refine ⟨subset_insert _ _, ?_, ok⟩
    rw [card_insert_of_notMem fresh, n]

/-- Compatibility of the six labels is exactly the remaining obligation. -/
theorem unique_extension_iff {C : Family} (h : Packing C) (n : C.card = 39) :
    (∃! D : Family, C ⊆ D ∧ Opt D) ↔
      ∀ B ∈ C, (deficient C ∩ B).card ≤ 2 := by
  constructor
  · rintro ⟨D, ok, _⟩
    exact ((completion_iff h n D).mp ok).2
  · intro fits
    exact ⟨insert (deficient C) C, (completion_iff h n _).mpr ⟨rfl, fits⟩,
      fun D ok => ((completion_iff h n D).mp ok).1⟩

end Twenty
