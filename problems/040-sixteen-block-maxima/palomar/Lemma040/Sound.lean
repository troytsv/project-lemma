module

public import Lemma040.Digits

@[expose] public section

namespace Column

def unitRow (i n : Nat) : List Nat :=
  (List.range n).reverse.map (fun j => if i == j then half else 0)

theorem unit_step (i n : Nat) :
    unitRow i (n+1) = (if i == n then half else 0) :: unitRow i n := by
  simp [unitRow, List.range_succ]

theorem unit_len (i n : Nat) : (unitRow i n).length = n := by simp [unitRow]

theorem unit_sum (i n : Nat) : (unitRow i n).sum = if i < n then half else 0 := by
  induction n with
  | zero => simp [unitRow]
  | succ n ih =>
    rw [unit_step, List.sum_cons, ih]
    simp only [beq_iff_eq]
    split <;> split <;> split <;> omega

theorem unit_tally (i n x : Nat) :
    tally x (unitRow i n) = if i < n ∧ x.testBit i then half else 0 := by
  induction n with
  | zero => simp [unitRow,tally]
  | succ n ih =>
    rw [unit_step, tally, ih, unit_len]
    rcases Nat.lt_trichotomy i n with hi | hi | hi
    · simp [hi, Nat.lt_succ_of_lt hi, Nat.ne_of_lt hi]
    · subst i; simp
    · simp [Nat.not_lt_of_gt hi, Nat.not_lt_of_ge hi, Nat.ne_of_gt hi]

theorem col_bit (x i : Nat) (hx : x < 2^16) (hi : i < 16) :
    (col i).testBit (index x) = x.testBit i := by
  have h := read_spread (unitRow i 16) 0 x
    (by rw [unit_sum,ite_eq_left hi]; decide) (by rwa [unit_len])
  rw [unit_tally, spread, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at h
  change (pack (unitRow i 16)).testBit (index x) = _
  rw [h]
  cases b : x.testBit i <;> simp [hi, half] <;> decide

theorem common (x m n : Nat) (hx : x < 2^16) (hn : n ≤ 16) :
    (touchAux m n).testBit (index x) = true ↔
      ∃ i < n, x.testBit i = true ∧ m.testBit i = true := by
  induction n with
  | zero => simp [touchAux]
  | succ n ih =>
    have hl : n < 16 := hn
    rw [touchAux]
    by_cases hm : m.testBit n
    · simp only [hm, ite_true, Nat.testBit_or, Bool.or_eq_true, col_bit x n hx hl,
        ih (Nat.le_of_lt hl)]
      constructor
      · rintro (h|⟨i,hi,hx',hm'⟩)
        · exact ⟨n,Nat.lt_succ_self _,h,hm⟩
        · exact ⟨i,by omega,hx',hm'⟩
      · rintro ⟨i,hi,ht⟩
        by_cases he : i = n
        · exact Or.inl (he ▸ ht.1)
        · exact Or.inr ⟨i,by omega,ht⟩
    · simp only [ite_eq_right hm, ih (Nat.le_of_lt hl)]
      constructor
      · rintro ⟨i,hi,ht⟩
        exact ⟨i,by omega,ht⟩
      · rintro ⟨i,hi,ht⟩
        have hin : i ≠ n := by rintro rfl; exact hm ht.2
        exact ⟨i,by omega,ht⟩

theorem all_guard (x : Nat) (hx : x < 2^16) :
    (half * ones 16).testBit (index x) = true := by
  have z : ∀ n : Nat, pack (List.replicate n 0) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, pack, ih]
  have h := read_spread (List.replicate 16 0) half x (by decide)
    (by rwa [List.length_replicate])
  have t : tally x (List.replicate 16 0) = 0 := by
    generalize 16 = n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, tally, ih]
  rw [spread, z, List.length_replicate, Nat.zero_add, t, Nat.add_zero] at h
  rw [h]
  decide

def intersects (x m : Nat) : Prop :=
  ∃ i < 16, x.testBit i = true ∧ m.testBit i = true

theorem target (ms : List Nat) (x : Nat) (hx : x < 2^16) :
    (wanted ms).testBit (index x) = true ↔ 5 ≤ count x ∧ ∀ m ∈ ms, intersects x m := by
  induction ms with
  | nil =>
    rw [wanted,Nat.testBit_and, all_guard x hx, Bool.true_and,
      flag _ _ _ (by decide) hx (by decide) (by decide)]
    simp [count]
  | cons m ms ih =>
    rw [wanted,Nat.testBit_and,Bool.and_eq_true,ih]
    have h : (touch m).testBit (index x) = true ↔ intersects x m :=
      common x m 16 hx (Nat.le_refl 16)
    rw [h, List.forall_mem_cons]
    exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨b,a,c⟩ => ⟨a,b,c⟩⟩

theorem large_sound (ms p : List Nat) (d : Nat)
    (len : p.length = 16) (total : p.sum < half) (hd : d ≤ half)
    (ok : check ms p d = true) (x : Nat) (hx : x < 2^16)
    (size : 5 ≤ count x) (hits : ∀ m ∈ ms, intersects x m) :
    d ≤ cost p x := by
  have top := (target ms x hx).mpr ⟨size,hits⟩
  have e : wanted ms &&& flags p d = wanted ms := eq_of_beq ok
  have point := congrArg (fun w => Nat.testBit w (index x)) e
  simp only [Nat.testBit_and,top,Bool.true_and] at point
  exact (flag p d x len hx total hd).mp point

end Column
