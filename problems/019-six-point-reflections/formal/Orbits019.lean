import Physical
import ReflectionCore

open Finset

namespace Orbits019

def residueShape (p : ℕ) (i : Fin 4) : Finset (ZMod p) :=
  (Reflection019.extremalShape i).image (fun n : ℤ => (n : ZMod p))

private def coord : Fin 4 → Fin 6 → ℤ :=
  ![![0, 1, 3, 7, 9, 12], ![0, 1, 4, 6, 9, 10], ![0, 2, 3, 7, 8, 10],
    ![0, 2, 5, 6, 9, 11]]

private def anchor : Fin 4 → ℤ := ![0, 0, 2, 5]

def endpoint : Fin 4 → ℤ := ![12, 10, 10, 11]

private theorem shape_coordinates (i : Fin 4) :
    Reflection019.extremalShape i = univ.image (coord i) := by
  fin_cases i <;> decide +kernel

private theorem mem_residueShape {p : ℕ} {i : Fin 4} {z : ZMod p} :
    z ∈ residueShape p i ↔ ∃ k : Fin 6, (coord i k : ZMod p) = z := by
  simp [residueShape, shape_coordinates, image_image, Function.comp_def]

private theorem anchors (i : Fin 4) :
    anchor i ∈ Reflection019.extremalShape i ∧
      anchor i + 1 ∈ Reflection019.extremalShape i := by
  fin_cases i <;> decide +kernel

private def Admitted (i j : Fin 4) (a b : Fin 6) : Prop :=
  i = j ∧ ((coord i a = anchor j ∧ coord i b = anchor j + 1) ∨
    (j ≠ 0 ∧ coord i a = endpoint j - anchor j ∧ coord i b = endpoint j - (anchor j + 1)))

private def mismatch (i j : Fin 4) (a b x y : Fin 6) : ℤ :=
  coord i a + (coord i b - coord i a) * (coord j x - anchor j) - coord i y

/-- A nonidentity or nonreflection map misses a target at a place where every possible
    integer congruence obstruction has nonzero magnitude below 49. -/
private theorem certificate : ∀ (i j : Fin 4) (a b : Fin 6), a ≠ b →
    Admitted i j a b ∨ ∃ x : Fin 6, ∀ y : Fin 6,
      mismatch i j a b x y ≠ 0 ∧ (mismatch i j a b x y).natAbs < 49 := by
  unfold Admitted
  decide +kernel

private theorem cast_ne_zero {p : ℕ} (hp : 49 ≤ p) {n : ℤ}
    (hn : n ≠ 0) (hsmall : n.natAbs < 49) : (n : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h
  obtain ⟨k, hk⟩ := hd
  have hd' : p ∣ n.natAbs := by
    refine ⟨k.natAbs, ?_⟩
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hle := Nat.le_of_dvd hpos hd'
  omega

private def FieldCertificate (p : ℕ) : Prop :=
  ∀ (i j : Fin 4) (a b : Fin 6), a ≠ b →
    Admitted i j a b ∨ ∃ x : Fin 6, ∀ y : Fin 6, (mismatch i j a b x y : ZMod p) ≠ 0

private def smallPrime : Fin 6 → ℕ := ![29, 31, 37, 41, 43, 47]

private theorem small_certificate : ∀ (k : Fin 6) (i j : Fin 4) (a b : Fin 6), a ≠ b →
    Admitted i j a b ∨ ∃ x : Fin 6, ∀ y : Fin 6,
      ¬ (smallPrime k : ℤ) ∣ mismatch i j a b x y := by
  unfold Admitted
  decide +kernel

private theorem field_certificate {p : ℕ} (hp : p.Prime) (hmin : 29 ≤ p) :
    FieldCertificate p := by
  intro i j a b hab
  by_cases hlarge : 49 ≤ p
  · exact (certificate i j a b hab).imp_right fun ⟨x, hx⟩ =>
      ⟨x, fun y => cast_ne_zero hlarge (hx y).1 (hx y).2⟩
  have hpr : ∃ k : Fin 6, p = smallPrime k := by
    interval_cases p <;> first
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩
    | exact ⟨5, rfl⟩
    | norm_num at hp
  obtain ⟨k, rfl⟩ := hpr
  exact (small_certificate k i j a b hab).imp_right fun ⟨x, hx⟩ =>
    ⟨x, fun y hz => hx y ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)⟩

theorem map_parameters {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) {i j : Fin 4}
    {t d : ZMod p} (hd : d ≠ 0)
    (h : residueShape p i = (residueShape p j).image (Prime019.affine t d)) :
    i = j ∧ ((t = 0 ∧ d = 1) ∨ (j ≠ 0 ∧ t = (endpoint j : ZMod p) ∧ d = -1)) := by
  have map_mem (z : ℤ) (hz : z ∈ Reflection019.extremalShape j) :
      ∃ k : Fin 6, (coord i k : ZMod p) = Prime019.affine t d (z : ZMod p) := by
    apply mem_residueShape.mp
    rw [h]
    exact mem_image_of_mem _ (mem_image_of_mem (fun n : ℤ => (n : ZMod p)) hz)
  obtain ⟨a, ha⟩ := map_mem _ (anchors j).1
  obtain ⟨b, hb⟩ := map_mem _ (anchors j).2
  simp only [Prime019.affine, Int.cast_add, Int.cast_one] at ha hb
  have hd' : d = (coord i b : ZMod p) - (coord i a : ZMod p) := by
    linear_combination ha - hb
  have hab : a ≠ b := by
    rintro rfl
    exact hd (hd'.trans (sub_self _))
  rcases field_certificate (Fact.out : p.Prime) hp i j a b hab with hallowed | ⟨x, hx⟩
  · obtain ⟨hij, hallowed | hallowed⟩ := hallowed
    · obtain ⟨hacoord, hbcoord⟩ := hallowed
      simp only [hacoord, hbcoord, Int.cast_add, Int.cast_one] at ha hd'
      have hone : d = 1 := by linear_combination hd'
      rw [hone] at ha
      exact ⟨hij, Or.inl ⟨by linear_combination -ha, hone⟩⟩
    · obtain ⟨hj, hacoord, hbcoord⟩ := hallowed
      simp only [hacoord, hbcoord, Int.cast_sub, Int.cast_add, Int.cast_one] at ha hb hd'
      have hneg : d = -1 := by linear_combination hd'
      rw [hneg] at ha
      exact ⟨hij, Or.inr ⟨hj, by linear_combination -ha, hneg⟩⟩
  · have hmem : coord j x ∈ Reflection019.extremalShape j := by
      rw [shape_coordinates]
      exact mem_image_of_mem _ (mem_univ x)
    obtain ⟨y, hy⟩ := map_mem _ hmem
    have hzero : (mismatch i j a b x y : ZMod p) = 0 := by
      simp only [mismatch, Int.cast_sub, Int.cast_add, Int.cast_mul]
      unfold Prime019.affine at hy
      rw [← hd']
      linear_combination ha - hy
    exact (hx y hzero).elim

theorem distinct_of_large {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) {i j : Fin 4}
    (h : Prime019.HasAffineShape (residueShape p i) (residueShape p j)) : i = j := by
  obtain ⟨_, _, hd, he⟩ := h
  exact (map_parameters hp hd he).1

theorem unique_shape {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) {A : Finset (ZMod p)}
    {i j : Fin 4} (hi : Prime019.HasAffineShape A (residueShape p i))
    (hj : Prime019.HasAffineShape A (residueShape p j)) : i = j :=
  distinct_of_large hp (Prime019.shape_trans (Prime019.shape_symm hi) hj)

theorem distinct {p : ℕ} [Fact p.Prime] (hp : 71 ≤ p) {i j : Fin 4}
    (h : Prime019.HasAffineShape
      ((Reflection019.extremalShape i).image (fun n : ℤ => (n : ZMod p)))
      ((Reflection019.extremalShape j).image (fun n : ℤ => (n : ZMod p)))) : i = j :=
  distinct_of_large (by omega) h

private theorem integer_reflection {i : Fin 4} (hi : i ≠ 0) :
    (Reflection019.extremalShape i).image (fun x : ℤ => endpoint i - x) =
      Reflection019.extremalShape i := by
  fin_cases i
  · exact (hi rfl).elim
  all_goals decide +kernel

theorem stabilizer {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) (i : Fin 4)
    (t d : ZMod p) :
    (d ≠ 0 ∧ residueShape p i = (residueShape p i).image (Prime019.affine t d)) ↔
      (t = 0 ∧ d = 1) ∨ (i ≠ 0 ∧ t = (endpoint i : ZMod p) ∧ d = -1) := by
  constructor
  · rintro ⟨hd, he⟩
    exact (map_parameters hp hd he).2
  · rintro (⟨rfl, rfl⟩ | ⟨hi, rfl, rfl⟩)
    · have hid : Prime019.affine (0 : ZMod p) 1 = id := by
        funext z
        simp [Prime019.affine]
      exact ⟨one_ne_zero, by rw [hid, image_id]⟩
    · refine ⟨neg_ne_zero.mpr one_ne_zero, ?_⟩
      have hc := congrArg (fun A : Finset ℤ => A.image (fun z : ℤ => (z : ZMod p)))
        (integer_reflection hi)
      simpa [residueShape, image_image, Function.comp_def, Prime019.affine, sub_eq_add_neg]
        using hc.symm

#print axioms distinct
#print axioms stabilizer

end Orbits019
