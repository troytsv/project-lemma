module

public import Lemma040.Scalars

@[expose] public section

namespace Cov

theorem Renamed.trans {A B C} (h : Renamed A B) (k : Renamed B C) : Renamed A C := by
  obtain ⟨f, bf, hf, sf, fwd, bwd⟩ := h
  obtain ⟨g, bg, hg, sg, fw, bw⟩ := k
  refine ⟨fun i => g (f i), fun i hi => bg _ (bf i hi), ?_, ?_, ?_, ?_⟩
  · intro i j bi bj eq
    exact hf i j bi bj (hg (f i) (f j) (bf i bi) (bf j bj) eq)
  · intro i bi
    obtain ⟨j, bj, rfl⟩ := sg _ bi
    obtain ⟨l, bl, rfl⟩ := sf _ bj
    exact ⟨l, bl, rfl⟩
  · intro x hx
    obtain ⟨y, hy, xy⟩ := fwd x hx
    obtain ⟨z, hz, yz⟩ := fw y hy
    exact ⟨z, hz, fun i hi => (xy i hi).trans (yz _ (bf i hi))⟩
  · intro z hz
    obtain ⟨y, hy, yz⟩ := bw z hz
    obtain ⟨x, hx, xy⟩ := bwd y hy
    exact ⟨x, hx, fun i hi => (xy i hi).trans (yz _ (bf i hi))⟩

def Rows (A : List Nat) : Prop :=
  A.Nodup ∧ ∀ a ∈ A, a < 2^16

namespace Transport

structure Bij (f : Nat → Nat) : Prop where
  bound : ∀ i, i < 16 → f i < 16
  inj : ∀ i j, i < 16 → j < 16 → f i = f j → i = j
  sur : ∀ j, j < 16 → ∃ i, i < 16 ∧ f i = j

variable {f : Nat → Nat}

def encode (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => encode bits n ||| (if bits n then 2^n else 0)

theorem encode_spec (bits : Nat → Bool) (i n : Nat) :
    (encode bits n).testBit i = true ↔ i < n ∧ bits i = true := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have b : (if bits n then 2^n else 0 : Nat).testBit i = true ↔
        bits n = true ∧ n = i := by
      cases bits n <;> simp [Nat.testBit_two_pow]
    rw [encode, Nat.testBit_or, Bool.or_eq_true, b, ih]
    by_cases e : n = i
    · subst n
      simp
    simp only [e, and_false, or_false]
    have : i < n ↔ i < n + 1 := by omega
    exact and_congr_left' this

def push (f : Nat → Nat) (x : Nat) :=
  encode (fun j => (List.range 16).any (fun i => x.testBit i && f i == j)) 16
def pull (f : Nat → Nat) (y : Nat) :=
  encode (fun i => y.testBit (f i)) 16

theorem below (bits : Nat → Bool) : encode bits 16 < 2^16 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro pos
  exact Nat.not_lt_of_ge hi ((encode_spec _ _ _).mp pos).1

theorem pullBit (f y) {i : Nat} (hi : i < 16) :
    (pull f y).testBit i = y.testBit (f i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [pull, encode_spec, hi, true_and]

theorem sendBit (b : Bij f) (x : Nat) {i : Nat} (hi : i < 16) :
    x.testBit i = (push f x).testBit (f i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [push, encode_spec, b.bound i hi, true_and, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro xi
    exact ⟨i, hi, xi, rfl⟩
  · rintro ⟨j, hj, xj, eq⟩
    rw [← b.inj j i hj hi eq]
    exact xj

theorem low_ext {x y : Nat} (bx : x < 2^16) (by' : y < 2^16)
    (bits : ∀ i, i < 16 → x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16
  · exact bits i hi
  have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bx le),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le by' le)]

theorem inverse {x y : Nat} (bx : x < 2^16)
    (h : ∀ i, i < 16 → x.testBit i = y.testBit (f i)) : pull f y = x :=
  low_ext (below _) bx (fun i hi => (pullBit f y hi).trans (h i hi).symm)

theorem map_unique {l : List Nat} (dg : l.Nodup) (g : Nat → Nat)
    (inj : ∀ i j, i ∈ l → j ∈ l → g i = g j → i = j) : (l.map g).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨absent, uniq⟩ := List.nodup_cons.mp dg
    refine List.nodup_cons.mpr ⟨?_, ih uniq (fun i j h k => inj i j (.tail a h) (.tail a k))⟩
    intro hit
    obtain ⟨j, hj, e⟩ := List.mem_map.mp hit
    exact absent ((inj j a (.tail a hj) (.head _) e) ▸ hj)

theorem reindex (b : Bij f) : ((List.range 16).map f).Perm (List.range 16) := by
  refine (List.perm_ext_iff_of_nodup (map_unique List.nodup_range f ?_) List.nodup_range).mpr ?_
  · intro i j hi hj
    exact b.inj i j (List.mem_range.mp hi) (List.mem_range.mp hj)
  intro i
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact b.bound _ hu
  · exact b.sur i

theorem count_pull (b : Bij f) (y : Nat) : count 16 (pull f y) = count 16 y := by
  have h := ((reindex b).filter y.testBit).length_eq
  rw [List.filter_map, List.length_map] at h
  unfold count
  rw [← h]
  exact congrArg List.length (List.filter_congr (fun i hi => pullBit f y (List.mem_range.mp hi)))

theorem coeff_pull (b : Bij f) (y z : Nat) :
    coeff (pull f y) (pull f z) = coeff y z := by
  have h := ((reindex b).filter (fun j => y.testBit j && z.testBit j)).length_eq
  rw [List.filter_map, List.length_map] at h
  unfold coeff
  rw [← h]
  congr 2
  apply List.filter_congr
  intro i hi
  rw [pullBit _ _ (List.mem_range.mp hi), pullBit _ _ (List.mem_range.mp hi)]
  rfl

theorem extend {A B x} (r : Renamed A B) (ha : Rows A) (hb : Rows B) (gx : Good A x) :
    ∃ (f : Nat → Nat) (y : Nat), Bij f ∧ Good B y ∧
      ((y::B).map (pull f)).Perm (x::A) ∧ Renamed (x::A) (y::B) := by
  obtain ⟨f, bd, inj, onto, ab, ba⟩ := r
  have b : Bij f := ⟨bd, inj, onto⟩
  let y := push f x
  have send : ∀ i, i < 16 → x.testBit i = y.testBit (f i) := fun _ hi => sendBit b x hi
  have back := inverse gx.1.1 send
  have pi : (B.map (pull f)).Perm A := by
    apply (List.perm_ext_iff_of_nodup (map_unique hb.1 (pull f) ?_) ha.1).mpr
    · intro z
      constructor
      · intro h
        obtain ⟨a, h, e⟩ := List.mem_map.mp h
        obtain ⟨t, ht, e'⟩ := ba a h
        rwa [← e, inverse (ha.2 t ht) e']
      intro h
      obtain ⟨a, ha', eq⟩ := ab z h
      exact List.mem_map.mpr ⟨a, ha', inverse (ha.2 z h) eq⟩
    intro i j hi hj e
    apply low_ext (hb.2 i hi) (hb.2 j hj)
    intro l hl
    obtain ⟨k, hk, rfl⟩ := onto _ hl
    rw [← pullBit f i hk, ← pullBit f j hk, e]
  refine ⟨f, y, b, ⟨⟨below _, ?_⟩, ?_, ?_⟩, ?_, ⟨f, bd, inj, onto, ?_, ?_⟩⟩
  · rw [← count_pull b, back]
    exact gx.1.2
  · intro h
    exact gx.2.1 (pi.mem_iff.mp (List.mem_map.mpr ⟨y, h, back⟩))
  · intro c hc
    obtain ⟨a, ha', rel⟩ := ba c hc
    obtain ⟨i, hi, xi, ai⟩ := gx.2.2 a ha'
    exact ⟨f i, bd _ hi, (send i hi).symm.trans xi, (rel i hi).symm.trans ai⟩
  · rw [List.map_cons, back]
    exact .cons x pi
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | ha'
    · exact ⟨y, .head _, send⟩
    obtain ⟨v, hv, tv⟩ := ab _ ha'
    exact ⟨v, .tail y hv, tv⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hb'
    · exact ⟨x, .head _, send⟩
    obtain ⟨v, hv, tv⟩ := ba _ hb'
    exact ⟨v, .tail x hv, tv⟩

open Std Lean.Grind Lean.Grind.AddCommMonoid

theorem sum_perm {M : Type u} [NatModule M] {A B : List M} (h : A.Perm B) :
    A.sum = B.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; rw [add_left_comm]
  | trans _ _ ih ik => exact ih.trans ik

end Transport

open Std Lean.Grind Transport

/-- The tested parent may have any ordering and any labeling of the whole
    sixteen-point ground set. The added mask travels along the same bijection. -/
theorem Routes.fromCopy {p q A B Z} (proof : Routes p q B Z)
    (r : Renamed A B) (ha : Rows A) (hb : Rows B)
    {M : Type u} [NatModule M] [LE M] [IsPreorder M] [OrderedAdd M]
    [LT M] [LawfulOrderLT M]
    (x : Nat) (gx : Good A x) (w : Nat → M) (s : M)
    (hw : ∀ y ∈ x :: A, 0 ≤ w y) (hs : 0 ≤ s)
    (rows : ∀ y ∈ x :: A, ((x :: A).map (fun z => coeff y z • w z)).sum ≤ (3 : Nat) • s)
    (strict : p • s < q • ((x :: A).map w).sum) :
    ∃ T ∈ Z, Renamed (x :: A) T := by
  obtain ⟨f, y, b, gy, pi, ext⟩ := extend r ha hb gx
  have lift : ∀ t ∈ y::B, pull f t ∈ x::A := fun t ht =>
    pi.mem_iff.mp (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have sum (g : Nat → M) :
      ((y::B).map (fun j => g (pull f j))).sum = ((x::A).map g).sum := by
    have eq := sum_perm (pi.map g)
    rw [List.map_map] at eq
    exact eq
  suffices ∃ T ∈ Z, Renamed (y::B) T by
    obtain ⟨T, ht, h⟩ := this
    exact ⟨T, ht, ext.trans h⟩
  apply proof.coversScalar y gy (fun i => w (pull f i)) s
    (fun t ht => hw _ (lift t ht)) hs
  · intro t ht
    have h := rows _ (lift t ht)
    rw [← sum] at h
    simpa only [coeff_pull b] using h
  · rw [sum]
    exact strict

end Cov
