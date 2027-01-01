import ShiftLoads
import TripleExact

/-! Attainment uses only the three shortest covering examples.
Sum the input bits over the fibres of reduction modulo the shorter length. -/

namespace TriplePeriod.Faults

open Module

variable {n m c : ℕ} [NeZero n]

private noncomputable def collapse (d : m ∣ n) : Word n →ₗ[Bit] Word m where
  toFun x j := ∑ i : ZMod n, if ZMod.castHom d (ZMod m) i = j then x i else 0
  map_add' x y := by
    funext j
    change (∑ i : ZMod n, if ZMod.castHom d (ZMod m) i = j then x i + y i else 0) =
      (∑ i : ZMod n, if ZMod.castHom d (ZMod m) i = j then x i else 0) +
      (∑ i : ZMod n, if ZMod.castHom d (ZMod m) i = j then y i else 0)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases eq : ZMod.castHom d (ZMod m) i = j
    · simp only [ite_eq_left eq]
    · simp only [ite_eq_right eq, add_zero]
  map_smul' a x := by
    funext j
    change (∑ i : ZMod n, if ZMod.castHom d (ZMod m) i = j then a • x i else 0) =
      a • (∑ i : ZMod n, if ZMod.castHom d (ZMod m) i = j then x i else 0)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases eq : ZMod.castHom d (ZMod m) i = j
    · simp only [ite_eq_left eq]
    · simp only [ite_eq_right eq, smul_zero]

private theorem collapse_at (d : m ∣ n) (x : Word n) (j : ZMod m) :
    collapse d x j = ∑ i : ZMod n, if ZMod.castHom d (ZMod m) i = j then x i else 0 := rfl

private theorem collapse_move (d : m ∣ n) (s : ℕ) (x : Word n) :
    collapse d (move s x) = move s (collapse d x) := by
  funext j
  rw [move_at, collapse_at, collapse_at]
  let e : ZMod n ≃ ZMod n := {
    toFun := fun t => t + (s : ZMod n)
    invFun := fun t => t - (s : ZMod n)
    left_inv := fun t => add_sub_cancel_right t _
    right_inv := fun t => sub_add_cancel t _ }
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  change (if ZMod.castHom d (ZMod m) i = j then x (i + (s : ZMod n)) else 0) =
    if ZMod.castHom d (ZMod m) (i + (s : ZMod n)) = j + (s : ZMod m)
      then x (i + (s : ZMod n)) else 0
  simp only [map_add, map_natCast, add_left_inj]

private theorem collapse_spike (d : m ∣ n) (s : ℕ) :
    collapse d (spike n s) = spike m s := by
  funext j
  rw [collapse_at, Finset.sum_eq_single (s : ZMod n)]
  · simp only [map_natCast]
    simp [spike, eq_comm]
  · intro i _ ne
    simp [spike, ne]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

variable [NeZero m]

private theorem collapse_onto (d : m ∣ n) : Function.Surjective (collapse d) := by
  intro y
  refine ⟨∑ j : ZMod m, y j • move (-j).val (spike n 0), ?_⟩
  simp only [map_sum, map_smul, collapse_move, collapse_spike]
  exact (expandSpikes y).symm

omit [NeZero n] [NeZero m] in
private theorem initial_segments {U : Submodule Bit (Word n)}
    (hit : ∀ x : Word n, ∃ j : Fin m, move j.val x ∈ U)
    (h : ℕ) (room : h * m ≤ n) :
    Safe U (Finset.univ.filter (fun s : Fin n => s.val < h * m)) h := by
  classical
  apply (enough _).mpr
  intro x
  let S := Finset.univ.filter (fun s : Fin n => s.val < h * m)
  let j (i : Fin h) := (hit (move (i.val * m) x)).choose
  let u (i : Fin h) := i.val * m + (j i).val
  have stop (i : Fin h) : u i < (i.val + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left (j i).isLt _
  have cap (i : Fin h) := (stop i).trans_le (Nat.mul_le_mul_right m i.isLt)
  let f (i : Fin h) : ↥S :=
    ⟨⟨u i, (cap i).trans_le room⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, cap i⟩⟩
  have lt {i l : Fin h} (a : i.val < l.val) : u i < u l :=
    (stop i).trans_le ((Nat.mul_le_mul_right m a).trans (Nat.le_add_right _ _))
  have inj : Function.Injective f := by
    intro i l e
    have eq : u i = u l := congrArg (fun p : ↥S => p.val.val) e
    rcases Nat.lt_trichotomy i.val l.val with low | same | high
    · exact ((lt low).ne eq).elim
    · exact Fin.ext same
    · exact ((lt high).ne eq.symm).elim
  refine ⟨⟨f, inj⟩, ?_⟩
  intro i
  change move (i.val * m + (j i).val) x ∈ U
  rw [Nat.add_comm, move_add]
  exact (hit (move (i.val * m) x)).choose_spec

/-- The same lifted subspace serves every admissible number of erasures. -/
theorem uniform (d : m ∣ n) (U : Submodule Bit (Word m)) (cov : Covers U)
    (dim : finrank Bit U + c = m) :
    ∃ V : Submodule Bit (Word n), finrank Bit V + c = n ∧
      ∀ h : ℕ, h * m ≤ n →
        Safe V (Finset.univ.filter (fun s : Fin n => s.val < h * m)) h := by
  classical
  let : Field Bit := Field.ofIsUnitOrEqZero (fun t => by
    rcases bit_cases t with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl isUnit_one)
  refine ⟨U.comap (collapse d), ?_, ?_⟩
  · have sur : Function.Surjective (U.mkQ.comp (collapse d)) :=
      U.mkQ_surjective.comp (collapse_onto d)
    have rank := (U.mkQ.comp (collapse d)).finrank_range_add_finrank_ker
    have dimQ := U.finrank_quotient_add_finrank
    have small : finrank Bit (Word m) = m := (finrank_pi Bit).trans (ZMod.card m)
    have big : finrank Bit (Word n) = n := (finrank_pi Bit).trans (ZMod.card n)
    rw [LinearMap.range_eq_top.mpr sur, finrank_top, LinearMap.ker_comp,
      Submodule.ker_mkQ, big] at rank
    rw [small] at dimQ
    omega
  · refine fun h room => initial_segments ?_ h room
    intro x
    obtain ⟨s, hs, u, hu, e⟩ := (rotated_iff U).mpr cov (collapse d x)
    have eq : move s (collapse d x) = u := by
      funext j
      rw [move_at, e, add_sub_cancel_right]
    refine ⟨⟨s,hs⟩, ?_⟩
    change collapse d (move s x) ∈ U
    rw [collapse_move, eq]
    exact hu

theorem attain (a c : ℕ) (hc : 0 < c) (fit : c ≤ min (2 ^ a) 3) :
    ∃ U : Submodule Bit (Word (3 * 2 ^ a)), finrank Bit U + c = 3 * 2 ^ a ∧
      ∀ h : ℕ, h * (3 * 2 ^ (c-1)) ≤ 3 * 2 ^ a →
        Safe U (Finset.univ.filter (fun s : Fin (3 * 2 ^ a) => s.val < h * (3 * 2 ^ (c-1)))) h := by
  have short := (le_min_iff.mp fit).1
  have three := (le_min_iff.mp fit).2
  have bound : c-1 ≤ a := by
    cases a with
    | zero => rw [pow_zero] at short; omega
    | succ a =>
      cases a with
      | zero => rw [pow_one] at short; omega
      | succ a => omega
  have size : min (2 ^ (c-1)) 3 = c := by
    have casesC : c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases casesC with rfl | rfl | rfl <;> decide
  have divides : 3 * 2 ^ (c-1) ∣ 3 * 2 ^ a := by
    refine ⟨2 ^ (a - (c-1)), ?_⟩
    rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le bound]
  obtain ⟨V, cover, rank⟩ := attained (c-1)
  rw [size] at rank
  exact uniform divides V cover rank

theorem prefix_size (n l : ℕ) (le : l ≤ n) :
    (Finset.univ.filter (fun s : Fin n => s.val < l)).card = l := by
  let f : Fin l ↪ Fin n :=
    ⟨fun i => ⟨i.val, i.isLt.trans_le le⟩,
      fun _ _ e => Fin.ext (congrArg (fun z : Fin n => z.val) e)⟩
  have eq : Finset.univ.filter (fun s : Fin n => s.val < l) = Finset.univ.map f := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  rw [eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Budget for one fixed set, with any fewer than h chosen positions unavailable. -/
theorem budget (a c h k : ℕ) (hc : 0 < c) (hh : 0 < h) :
    (∃ U : Submodule (ZMod 2) (ZMod (3 * 2 ^ a) → ZMod 2), ∃ S : Finset (Fin (3 * 2 ^ a)),
      Module.finrank (ZMod 2) U + c = 3 * 2 ^ a ∧ S.card ≤ k ∧
      ∀ E : Finset (Fin (3 * 2 ^ a)), E.card < h → ∀ x : ZMod (3 * 2 ^ a) → ZMod 2,
        ∃ s ∈ S, s ∉ E ∧ ∃ u ∈ U, ∀ i : ZMod (3 * 2 ^ a), x i = u (i - (s.val : ZMod (3 * 2 ^ a)))) ↔
      c ≤ min (2 ^ a) 3 ∧ h * (3 * 2 ^ (c-1)) ≤ min k (3 * 2 ^ a) := by
  constructor
  · rintro ⟨U, S, dim, cap, good⟩
    have cov : RotatedCover U := by
      intro x
      obtain ⟨s, _, _, u, hu, eq⟩ := good ∅ hh x
      exact ⟨s.val, s.isLt, u, hu, eq⟩
    have up := (three_times_power a).1 U cov
    have low := total (U := U) (periodPow a) S good hh hc dim
    have size : S.card ≤ 3 * 2 ^ a := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ S
    exact ⟨Nat.le_of_add_le_add_left (dim.le.trans up), low.trans (le_min cap size)⟩
  · rintro ⟨fit, small⟩
    obtain ⟨cap, room⟩ := le_min_iff.mp small
    obtain ⟨U, dim, good⟩ := attain a c hc fit
    exact ⟨U, _, dim, (prefix_size _ _ room).le.trans cap, good h room⟩

end TriplePeriod.Faults
