import WatsonFull

/- Apply the row restriction only to labels whose product is nonempty. -/
namespace WatsonAllowed
open WatsonRect WatsonTagged WatsonFull
set_option autoImplicit false
variable {k m : Nat}

/-- The shape of one row set, without labeling its center in advance. -/
def RowShape (L : Row k → Prop) : Prop :=
  (∃ s : Row k, (¬ ∃ p : Fin k, s p = 4 ∧ ∀ i, s i = 4 → i = p) ∧
    ∀ r, L r ↔ r = s) ∨
  (∃ w : Fin k → Fin 4, ∃ b : Bool, ∀ r, L r ↔
    (∃ p : Fin k, r = fun i => if i = p then 4 else (w i).castSucc) ∨
    (b = true ∧ r = fun i => (w i).castSucc))

/-- Arbitrary Cartesian products. Impose the row rule only on nonempty
    products. A split star has several labels and independent column sets. -/
def Allowed (k m : Nat) : Prop :=
  ∃ (L : Row k → Fin m → Prop) (R : Fin m → Col k → Prop),
    (∀ i, (∃ x, L x i) → (∃ y, R i y) → RowShape (fun x => L x i)) ∧
    (∀ x y i, L x i → R i y → ∀ p, M (x p) (y p) = 1) ∧
    ∀ x y, (∀ p, M (x p) (y p) = 1) →
      ∃ i, L x i ∧ R i y ∧ ∀ j, L x j → R j y → j = i

private theorem code (L : Row k → Prop) (h : RowShape L) :
    ∃ z : Key k × Bool, Legal z.1 ∧ ∀ x, L x ↔ Left z.1 z.2 x := by
  rcases h with ⟨s, hs, eq⟩ | ⟨w, b, eq⟩
  · exact ⟨(.inl s, false), fun bad => hs ((single_iff s).mp bad), eq⟩
  · exact ⟨(.inr w, b), True.intro, eq⟩

private theorem shape (t : Key k) (b : Bool) (h : Legal t) :
    RowShape (Left t b) := by
  cases t with
  | inl s => exact .inl ⟨s, fun bad => h ((single_iff s).mpr bad), fun _ => Iff.rfl⟩
  | inr w => exact .inr ⟨w, b, fun _ => Iff.rfl⟩

-- Empty row sets are replaced by a legal center with no columns.
-- An empty column set needs no restriction on the supplied row set either.
private theorem encode (L : Row k → Prop) (R : Col k → Prop)
    (h : (∃ x, L x) → (∃ y, R y) → RowShape L) :
    ∃ z : Key k × Bool, Legal z.1 ∧ ∀ x y,
      (Left z.1 z.2 x ∧ ((∃ r, L r) ∧ R y)) ↔ (L x ∧ R y) := by
  classical
  by_cases live : (∃ x, L x) ∧ (∃ y, R y)
  · obtain ⟨z, ok, rows⟩ := code L (h live.1 live.2)
    exact ⟨z, ok, fun x _ =>
      ⟨fun p => ⟨(rows x).mpr p.1, p.2.2⟩,
       fun p => ⟨(rows x).mp p.1, live.1, p.2⟩⟩⟩
  · exact ⟨(.inr (fun _ => 0), false), True.intro, fun x y =>
      ⟨fun p => False.elim (live ⟨p.2.1, y, p.2.2⟩),
       fun p => False.elim (live ⟨⟨x, p.1⟩, y, p.2⟩)⟩⟩

theorem equivalence (k m : Nat) : Allowed k m ↔ Restricted k m := by
  constructor
  · rintro ⟨L, R, rule, safe, cover⟩
    let z (i : Fin m) := Classical.choose (encode (fun x => L x i) (R i) (rule i))
    have hz (i : Fin m) : Legal (z i).1 ∧ ∀ x y,
        (Left (z i).1 (z i).2 x ∧ ((∃ r, L r i) ∧ R i y)) ↔ (L x i ∧ R i y) :=
      Classical.choose_spec (encode (fun x => L x i) (R i) (rule i))
    refine ⟨fun i => (z i).1, fun i => (z i).2, fun i y => (∃ r, L r i) ∧ R i y,
      fun i => (hz i).1, ?_, ?_⟩
    · intro x y i hx hy
      obtain ⟨a, b⟩ := ((hz i).2 x y).mp ⟨hx, hy⟩
      exact safe x y i a b
    · intro x y xy
      obtain ⟨i, a, b, unique⟩ := cover x y xy
      obtain ⟨u, v⟩ := ((hz i).2 x y).mpr ⟨a, b⟩
      refine ⟨i, u, v, ?_⟩
      intro j c d
      obtain ⟨p, q⟩ := ((hz j).2 x y).mp ⟨c, d⟩
      exact unique j p q
  · rintro ⟨t, b, R, valid, safe, cover⟩
    exact ⟨fun x i => Left (t i) (b i) x, R,
      fun i _ _ => shape (t i) (b i) (valid i), safe, cover⟩

-- Check subtraction in the order printed in the theorem.
private theorem available (k : Nat) : k * 4^(k-1) + 4^k ≤ 5^k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have step : k * 4^k = k * 4^(k-1) * 4 := by
      cases k with
      | zero => rfl
      | succ n => rw [Nat.succ_sub_one, Nat.pow_succ, Nat.mul_assoc]
    rw [Nat.succ_sub_one, Nat.succ_mul, step, Nat.pow_succ 4 k, Nat.pow_succ 5 k]
    omega

theorem minimum_price (hk : 2 ≤ k) :
    Allowed k (5^k - k*4^(k-1) + 4^k - 2^k) ∧
      ∀ m, Allowed k m → 5^k - k*4^(k-1) + 4^k - 2^k ≤ m := by
  have price : 5^k - k*4^(k-1) + 4^k - 2^k = budget k := by
    unfold budget
    have hs : k * 4^(k-1) ≤ 5^k := Nat.le_trans (Nat.le_add_right _ _) (available k)
    rw [← Nat.sub_add_comm hs, Nat.sub_sub, Nat.add_comm (k * 4^(k-1)) (2^k)]
  rw [price]
  obtain ⟨w, least⟩ := WatsonFull.minimum hk
  exact ⟨(equivalence _ _).mpr w, fun n h => least n ((equivalence _ _).mp h)⟩

theorem four : Allowed 4 609 ∧ ∀ m, Allowed 4 m → 609 ≤ m :=
  minimum_price (k := 4) (by decide +kernel)

theorem five : Allowed 5 2837 ∧ ∀ m, Allowed 5 m → 2837 ≤ m :=
  minimum_price (k := 5) (by decide +kernel)

end WatsonAllowed
