import WatsonRect

/- Combine any two partitions without changing the order of coordinates.
   The bound for repeated groups of four also covers an empty remainder. -/
namespace WatsonTensor
open WatsonRect
set_option autoImplicit false

private theorem belowNext {n : Nat} (i : Nat) (j : Fin n) :
    i * n + j.val < i.succ * n := by
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left j.isLt _

private def label {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, Nat.lt_of_lt_of_le (belowNext _ j) (Nat.mul_le_mul_right n i.isLt)⟩

private theorem separate {m n : Nat} {i i' : Fin m} {j j' : Fin n}
    (e : label i j = label i' j') : i = i' ∧ j = j' := by
  have val : i.val * n + j.val = i'.val * n + j'.val := congrArg Fin.val e
  have hi : i = i' := by
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val i'.val with lt | eq | gt
    · have a := Nat.lt_of_lt_of_le (belowNext _ j) (Nat.mul_le_mul_right n lt)
      omega
    · exact eq
    · have a := Nat.lt_of_lt_of_le (belowNext _ j') (Nat.mul_le_mul_right n gt)
      omega
  subst i'
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel val)⟩

theorem product {k l m n : Nat} (p : Partition k m) (q : Partition l n) :
    Partition (k + l) (m * n) := by
  obtain ⟨A, B, s, t⟩ := p
  obtain ⟨C, D, u, v⟩ := q
  refine ⟨fun x z => ∃ i j, label i j = z ∧
      A (fun a => x (a.castAdd l)) i ∧ C (fun b => x (b.natAdd k)) j,
    fun z y => ∃ i j, label i j = z ∧
      B i (fun a => y (a.castAdd l)) ∧ D j (fun b => y (b.natAdd k)), ?_, ?_⟩
  · rintro x y z ⟨i, j, e, ha, hc⟩ ⟨i', j', f, hb, hd⟩
    obtain ⟨hi, hj⟩ := separate (e.trans f.symm)
    subst i'
    subst j'
    intro a
    exact Fin.addCases (m := k) (n := l) (motive := fun b => M (x b) (y b) = 1)
      (s _ _ _ ha hb) (u _ _ _ hc hd) a
  · intro x y h
    obtain ⟨i, ha, hb, uniq₁⟩ := t (fun a => x (a.castAdd l))
      (fun a => y (a.castAdd l)) (fun a => h (a.castAdd l))
    obtain ⟨j, hc, hd, uniq₂⟩ := v (fun b => x (b.natAdd k))
      (fun b => y (b.natAdd k)) (fun b => h (b.natAdd k))
    refine ⟨label i j, ⟨i, j, rfl, ha, hc⟩, ⟨i, j, rfl, hb, hd⟩, ?_⟩
    rintro z ⟨a, b, e, a₁, b₁⟩ ⟨c, d, f, a₂, b₂⟩
    obtain ⟨ha', hb'⟩ := separate (e.trans f.symm)
    subst c
    subst d
    rw [← e, uniq₁ a a₁ a₂, uniq₂ b b₁ b₂]

private theorem rows (r : Nat) : Partition r (5^r) := by
  have single : Partition 1 5 := by
    refine ⟨fun x i => x 0 = i, fun i y => M i (y 0) = 1, ?_, ?_⟩
    · intro x y i e h
      subst i
      exact Fin.forall_fin_one.mpr h
    · intro x y h
      exact ⟨x 0, rfl, h 0, fun _ e _ => e.symm⟩
  induction r with
  | zero =>
    change Partition 0 1
    exact ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ _ _ i => Fin.elim0 i,
      fun _ _ _ => ⟨0, trivial, trivial, fun j _ _ => Subsingleton.elim j 0⟩⟩
  | succ r ih =>
    rw [Nat.pow_succ]
    exact product ih single

theorem grouped (q r : Nat) : Partition (4 * q + r) (609^q * 5^r) := by
  induction q with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    exact rows r
  | succ q ih =>
    have width : 4 * q.succ + r = (4 * q + r) + 4 := by omega
    rw [width, Nat.pow_succ 609 q, Nat.mul_assoc, Nat.mul_comm 609 (5^r),
      ← Nat.mul_assoc (609^q) (5^r) 609]
    exact product ih fourth

theorem grouped_factors (q r : Nat) : Factors (4 * q + r) (609^q * 5^r) :=
  (grouped q r).factors

end WatsonTensor
