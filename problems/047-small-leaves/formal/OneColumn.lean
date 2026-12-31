import SparsePositive

/-!
Extraction of a single supported column. The support is sparse and all
degrees count multiplicities, including sums of repeated records.
-/

namespace SparsePacking

universe u
variable {α : Type u} [DecidableEq α]

private theorem vertex_divisor {n m : Nat} {E : Rows α}
    (p : Profile (n + 1) m E) (x : α) : n + 1 ∣ degree E [x] := by
  have h := p.divisible [x] (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
    (Nat.succ_le_succ (Nat.zero_le n))
  simpa only [List.length_singleton, Nat.add_sub_cancel] using h

/-- If a label were in every positive row, then the strength would divide m. -/
private theorem vertex_gap {n m : Nat} {E : Rows α}
    (p : Profile (n + 1) m E) (pos : 0 < m) (small : m < n + 1) (x : α) :
    degree E [x] < degree E [] := by
  apply Nat.lt_of_le_of_ne (degree_mono E (List.nil_subset [x]))
  intro full
  have div := vertex_divisor p x
  rw [full, p.mass, Nat.add_mul (n + 1) 1 m, Nat.one_mul] at div
  have h : n + 1 ∣ m :=
    (Nat.dvd_add_iff_right (Nat.dvd_mul_right (n + 1) m)).mpr div
  exact Nat.not_le_of_gt small (Nat.le_of_dvd pos h)

/-- A strict gap gives a positive row avoiding x. Ignore zero records. -/
private theorem avoiding_row {t : Nat} {E : Rows α} {x : α}
    (hu : Uniform t E) (gap : degree E [x] < degree E []) :
    ∃ T : List α, T.Nodup ∧ T.length = t ∧ x ∉ T ∧ 0 < degree E T := by
  induction E with
  | nil => exact False.elim (Nat.lt_irrefl 0 gap)
  | cons r E ih =>
    obtain ⟨T, w⟩ := r
    by_cases tail : degree E [x] < degree E []
    · obtain ⟨U, nd, len, out, live⟩ :=
        ih (fun s hs => hu s (List.mem_cons_of_mem _ hs)) tail
      refine ⟨U, nd, len, out, ?_⟩
      rw [degree]
      exact Nat.lt_of_lt_of_le live (Nat.le_add_left _ _)
    · have row : T.Nodup ∧ T.length = t := hu (T, w) List.mem_cons_self
      simp only [degree, ite_eq_left (List.nil_subset T)] at gap
      have out : x ∉ T := by
        intro hx
        have hxT : [x] ⊆ T := List.cons_subset.mpr ⟨hx, List.nil_subset T⟩
        rw [ite_eq_left hxT] at gap
        omega
      refine ⟨T, row.1, row.2, out, ?_⟩
      rw [degree, ite_eq_left (List.Subset.refl T)]
      omega

private theorem new_label {T U : List α} {x : α}
    (nd : U.Nodup) (len : U.length = T.length) (hx : x ∈ T) (out : x ∉ U) :
    ∃ y ∈ U, y ∉ T := by
  apply Decidable.byContradiction
  intro blocked
  have sub : U ⊆ T.erase x := by
    intro y hy
    have ne : y ≠ x := fun e => out (e ▸ hy)
    apply (List.mem_erase_of_ne ne).mpr
    exact Decidable.byContradiction (fun miss => blocked ⟨y, hy, miss⟩)
  have count := nd.length_le_of_subset sub
  rw [len, List.length_erase_of_mem hx] at count
  have pos := List.length_pos_of_mem hx
  omega

/-- No enumeration of the label type is needed. An arbitrary input label
seeds a positive row. A second row avoiding one of its points adds a label. -/
private theorem active_labels {n m : Nat} {E : Rows α}
    (p : Profile (n + 1) m E) (pos : 0 < m) (small : m < n + 1) :
    ∃ B : List α, B.Nodup ∧ B.length = n + 1 + 1 ∧ ∀ x ∈ B, 0 < degree E [x] := by
  have ne : E ≠ [] := by
    intro eq
    have mass := p.mass
    rw [eq, degree] at mass
    exact (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos (n + 1)) pos)) mass.symm
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil E ne
  obtain ⟨z, _⟩ := List.exists_mem_of_length_pos (l := r.1) (by
    rw [(p.uniform r hr).2]
    exact Nat.succ_pos n)
  obtain ⟨T, nd, len, _, live⟩ := avoiding_row p.uniform (vertex_gap p pos small z)
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := T) (by omega)
  obtain ⟨U, ud, ul, out, live'⟩ := avoiding_row p.uniform (vertex_gap p pos small x)
  obtain ⟨y, hy, fresh⟩ := new_label ud (ul.trans len.symm) hx out
  refine ⟨y :: T, List.nodup_cons.mpr ⟨fresh, nd⟩, by rw [List.length_cons, len], ?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with eq | inside
  · subst a
    exact Nat.lt_of_lt_of_le live'
      (degree_mono E (List.cons_subset.mpr ⟨hy, List.nil_subset U⟩))
  · exact Nat.lt_of_lt_of_le live
      (degree_mono E (List.cons_subset.mpr ⟨inside, List.nil_subset T⟩))

private theorem heavy_gap (n m : Nat) (pos : 0 < m) :
    n * ((n + 1 + 1) * m) < (n + 1) * ((n + 1) * m) := by
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  refine Nat.mul_lt_mul_of_pos_right ?_ pos
  rw [Nat.mul_add n (n + 1) 1, Nat.mul_one, Nat.add_mul n 1 (n + 1), Nat.one_mul]
  omega

/-- With no light point, every choice of t+1 active labels works. -/
private theorem heavy_column {n m : Nat} {E : Rows α} {B : List α}
    (p : Profile (n + 1) m E) (pos : 0 < m)
    (nd : B.Nodup) (len : B.length = n + 1 + 1)
    (heavy : ∀ x ∈ B, (n + 1) * m ≤ degree E [x]) :
    Column (n + 1) E B := by
  refine ⟨nd, len, ?_⟩
  intro x hx
  apply Nat.pos_of_ne_zero
  intro absent
  have count := missing_capacity E (B.erase x) ((n + 1) * m)
    (fun y hy => heavy y (List.mem_of_mem_erase hy)) absent
  have size : (B.erase x).length = n + 1 := by
    rw [List.length_erase_of_mem hx, len, Nat.add_sub_cancel]
  rw [size, Nat.add_sub_cancel, p.mass] at count
  exact Nat.not_le_of_gt (heavy_gap n m pos) count

/-- In the strict range one supported boundary can always be extracted
from positive mass. Testing just the chosen t+1 labels for lightness suffices.
Only the light branch recurses, on smaller strength. -/
theorem one_column {t m : Nat} {E : Rows α}
    (p : Profile t m E) (pos : 0 < m) (small : m < t) :
    ∃ B, Column t E B := by
  induction t generalizing m E with
  | zero => exact False.elim (Nat.not_lt_zero _ small)
  | succ n ih =>
    obtain ⟨B, nd, len, live⟩ := active_labels p pos small
    by_cases light : ∃ x ∈ B, degree E [x] < (n + 1) * m
    · obtain ⟨x, hx, low⟩ := light
      have active := live x hx
      obtain ⟨d, mass⟩ := vertex_divisor p x
      rw [mass] at active low
      have dp : 0 < d := Nat.pos_of_mul_pos_left active
      have lt : d < m := Nat.lt_of_mul_lt_mul_left low
      obtain ⟨C, _, hC⟩ := light_step x p small mass dp lt
        (fun q smaller => ih (m := d) (E := link x E) q dp smaller)
      exact ⟨C, hC⟩
    · refine ⟨B, heavy_column p pos nd len ?_⟩
      intro x hx
      exact Nat.le_of_not_lt (fun low => light ⟨x, hx, low⟩)

/-- Includes the zero profile, even when stored using nonempty lists. -/
theorem column_iff_positive {t m : Nat} {E : Rows α}
    (p : Profile t m E) (small : m < t) :
    (∃ B, Column t E B) ↔ 0 < m := by
  constructor
  · rintro ⟨B, _, len, rim⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := B) (by omega)
    have h := Nat.lt_of_lt_of_le (rim x hx) (degree_mono E (List.nil_subset (B.erase x)))
    rw [p.mass] at h
    exact Nat.pos_of_mul_pos_left h
  · exact fun pos => one_column p pos small

end SparsePacking
