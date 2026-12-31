import Init

/- Signed prescriptions for words on Watson's four ordinary row labels.
   This module bounds a family satisfying the distance condition. -/
namespace WatsonTagged
set_option autoImplicit false

abbrev Word (k : Nat) := Fin k → Fin 4
variable {k n : Nat}

def tail (x : Word (k + 1)) : Word k := fun i => x i.succ

/-- Hamming distance, counting one for each unequal pair of letters. -/
noncomputable def distance : Word k → Word k → Nat :=
  Nat.rec (motive := fun j => Word j → Word j → Nat)
    (fun _emptyLeft _emptyRight => 0)
    (fun _width d x y => (if x 0 = y 0 then 0 else 1) + d (tail x) (tail y)) k

private theorem distanceZero (x y : Word 0) : distance x y = 0 := rfl

private theorem distanceStep (x y : Word (k + 1)) :
    distance x y = (if x 0 = y 0 then 0 else 1) + distance (tail x) (tail y) := rfl

/-- True means always chosen, false means never chosen. -/
def sign (b : Bool) : Int := if b then 1 else -1

private theorem signSquare (b : Bool) : sign b * sign b = 1 := by cases b <;> rfl

private def put (a : Fin 4) (x : Word k) : Word (k + 1) :=
  Fin.cases (motive := fun _ => Fin 4) a x

private theorem recover (x : Word (k + 1)) : put (x 0) (tail x) = x := by
  funext i
  exact Fin.cases (motive := fun j => put (x 0) (tail x) j = x j) rfl (fun _ => rfl) i

private noncomputable def words (k : Nat) : List (Word k) :=
  Nat.rec (motive := fun j => List (Word j)) [fun _ => 0]
    (fun _ rows =>
      ((rows.map (put 0) ++ rows.map (put 1)) ++ rows.map (put 2)) ++ rows.map (put 3)) k

private theorem wordsZero : words 0 = [fun _ => 0] := rfl

private theorem wordsStep (k : Nat) :
    words (k + 1) =
      (((words k).map (put 0) ++ (words k).map (put 1)) ++ (words k).map (put 2)) ++
        (words k).map (put 3) := rfl

private theorem contains (x : Word k) : x ∈ words k := by
  induction k with
  | zero =>
    have e : x = (fun _ => 0) := funext fun i => Fin.elim0 i
    exact List.mem_singleton.mpr e
  | succ k ih =>
    have hx : x ∈ (words k).map (put (x 0)) :=
      List.mem_map.mpr ⟨tail x, ih (tail x), recover x⟩
    have letters : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide +kernel
    simp only [wordsStep, List.mem_append]
    rcases letters (x 0) with e|e|e|e <;> rw [e] at hx
    · exact .inl (.inl (.inl hx))
    · exact .inl (.inl (.inr hx))
    · exact .inl (.inr hx)
    · exact .inr hx

section Sums
variable {α β : Type}

private def total (xs : List α) (f : α → Int) : Int :=
  xs.foldr (fun x z => f x + z) 0

private theorem totalNil (f : α → Int) : total [] f = 0 := rfl

private theorem totalCons (x : α) (xs : List α) (f : α → Int) :
    total (x :: xs) f = f x + total xs f := rfl

private theorem appended (xs ys : List α) (f : α → Int) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => exact (Int.zero_add _).symm
  | cons x xs ih => rw [List.cons_append, totalCons, totalCons, ih, Int.add_assoc]

private theorem mapped (xs : List α) (p : α → β) (f : β → Int) :
    total (xs.map p) f = total xs (fun x => f (p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, totalCons, totalCons, ih]

private theorem constantSum (xs : List α) (c : Int) :
    total xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [totalNil]
  | cons x xs ih =>
    rw [totalCons, ih, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

private theorem additive (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [totalCons, ih]
    ac_rfl

private theorem factorL (xs : List α) (c : Int) (f : α → Int) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => exact (Int.mul_zero c).symm
  | cons x xs ih => rw [totalCons, totalCons, ih, Int.mul_add]

private theorem factorR (xs : List α) (c : Int) (f : α → Int) :
    total xs (fun x => f x * c) = total xs f * c := by
  induction xs with
  | nil => exact (Int.zero_mul c).symm
  | cons x xs ih => rw [totalCons, totalCons, ih, Int.add_mul]

private theorem exchange (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [totalNil, constantSum, Int.mul_zero]
  | cons x xs ih => simp only [totalCons, additive, ih]

private theorem expand (xs : List α) (idx : List β) (f : β → α → Int) :
    total xs (fun x => total idx (fun i => f i x) * total idx (fun j => f j x)) =
      total idx (fun i => total idx (fun j => total xs (fun x => f i x * f j x))) := by
  calc
    _ = total xs (fun x => total idx (fun i => total idx (fun j => f i x * f j x))) := by
      simp only [factorL, factorR]
    _ = total idx (fun i => total xs (fun x => total idx (fun j => f i x * f j x))) :=
      exchange xs idx (fun x i => total idx (fun j => f i x * f j x))
    _ = _ := by
      apply congrArg (total idx)
      funext i
      exact exchange xs idx (fun x j => f i x * f j x)

private theorem diagonal (l : List (Fin n)) (nd : l.Nodup) (i : Fin n) (c : Int) :
    total l (fun j => if i = j then c else 0) = if i ∈ l then c else 0 := by
  induction l with
  | nil => simp [totalNil]
  | cons j l ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp nd
    rw [totalCons, ih ht]
    by_cases h : i = j
    · subst i
      simp [hj]
    · simp [h]

-- Remove one occurrence at a time. The ambient list need only contain the chosen words.
private theorem restrict (f : α → Int) (nn : ∀ x, 0 ≤ f x)
    (w : β → α) (inj : ∀ i j, w i = w j → i = j)
    (c : Int) (values : ∀ i, f (w i) = c)
    (l : List β) (nd : l.Nodup) (xs : List α) (cover : ∀ i ∈ l, w i ∈ xs) :
    (l.length : Int) * c ≤ total xs f := by
  induction l generalizing xs with
  | nil =>
    simp only [List.length_nil, Int.natCast_zero, Int.zero_mul]
    clear cover
    induction xs with
    | nil => exact Int.le_refl 0
    | cons x xs ih => exact Int.add_nonneg (nn x) ih
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp nd
    obtain ⟨a, b, rfl⟩ := List.append_of_mem (cover i (by simp))
    have inside (j) (hj : j ∈ l) : w j ∈ a ++ b := by
      have h := cover j (List.mem_cons.mpr (.inr hj))
      have ne : w j ≠ w i := fun eq => hi (inj j i eq ▸ hj)
      simpa only [List.mem_append, List.mem_cons, ne, false_or] using h
    have t := ih ht (a ++ b) inside
    rw [appended] at t
    rw [List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul, appended, totalCons, values]
    omega

end Sums

private def entry (a b : Fin 4) : Int := (-1 : Int) ^ (if a = b then (0 : Nat) else 1)

private theorem letterGram :
    ∀ a b : Fin 4, entry 0 a * entry 0 b + entry 1 a * entry 1 b +
      entry 2 a * entry 2 b + entry 3 a * entry 3 b = if a = b then 4 else 0 := by
  decide +kernel

private noncomputable def kernel (x y : Word k) : Int := (-1 : Int) ^ distance x y

private theorem nextEntry (x y : Word (k + 1)) :
    kernel x y = entry (x 0) (y 0) * kernel (tail x) (tail y) := by
  unfold kernel entry
  rw [distanceStep, Int.pow_add]

-- Split the summation by its first letter, leaving the same tail sum four times.
open Classical in
private theorem orthogonal (x y : Word k) :
    total (words k) (fun z => kernel z x * kernel z y) =
      if x = y then (4 : Int) ^ k else 0 := by
  induction k with
  | zero =>
    have e : x = y := funext fun i => Fin.elim0 i
    subst y
    simp [wordsZero, totalCons, totalNil, kernel, distanceZero]
  | succ k ih =>
    have piece (a : Fin 4) :
        total ((words k).map (put a)) (fun z => kernel z x * kernel z y) =
        entry a (x 0) * entry a (y 0) *
          (if tail x = tail y then (4 : Int) ^ k else 0) := by
      rw [mapped, ← ih (tail x) (tail y), ← factorL]
      apply congrArg (total (words k))
      funext z
      rw [nextEntry, nextEntry]
      change entry a (x 0) * kernel z (tail x) * (entry a (y 0) * kernel z (tail y)) = _
      ac_rfl
    simp only [wordsStep, appended]
    rw [piece, piece, piece, piece,
      ← Int.add_mul, ← Int.add_mul, ← Int.add_mul, letterGram]
    by_cases e : x = y
    · subst y
      simp [Int.pow_succ']
    · by_cases h : x 0 = y 0
      · have d : tail x ≠ tail y := by
          intro t
          apply e
          exact (recover x).symm.trans (by rw [h, t, recover])
        simp [e, d]
      · simp [e, h]

variable (w : Fin n → Word k) (b : Fin n → Bool)

private noncomputable def column (i : Fin n) (x : Word k) : Int := sign (b i) * kernel x (w i)

private theorem gram (inj : ∀ i j, w i = w j → i = j) (i j : Fin n) :
    total (words k) (fun x => column w b i x * column w b j x) =
      if i = j then (4 : Int) ^ k else 0 := by
  calc
    _ = sign (b i) * sign (b j) *
        total (words k) (fun x => kernel x (w i) * kernel x (w j)) := by
      rw [← factorL]
      apply congrArg (total (words k))
      funext x
      unfold column
      ac_rfl
    _ = _ := by
      rw [orthogonal]
      by_cases h : i = j
      · subst j
        simp [signSquare]
      · have ne : w i ≠ w j := fun e => h (inj i j e)
        simp [h, ne]

private noncomputable def transform (x : Word k) : Int := total (List.finRange n) (fun i => column w b i x)

-- In the square expansion every off-diagonal term vanishes.
private theorem energy (inj : ∀ i j, w i = w j → i = j) :
    total (words k) (fun x => transform w b x * transform w b x) =
      (n : Int) * (4 : Int) ^ k := by
  unfold transform
  rw [expand (words k) (List.finRange n) (column w b)]
  have row (i : Fin n) :
      total (List.finRange n) (fun j =>
        total (words k) (fun x => column w b i x * column w b j x)) = (4 : Int) ^ k := by
    simp only [gram w b inj]
    rw [diagonal _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange i)]
  simp only [row, constantSum, List.length_finRange]

/-- Distinct words with compatible prescribed statuses, at any length. -/
theorem bound (inj : ∀ i j, w i = w j → i = j)
    (agree : ∀ i j, (-1 : Int) ^ distance (w i) (w j) = sign (b i) * sign (b j)) :
    n ≤ 2 ^ k := by
  have atWord (i : Fin n) : transform w b (w i) = (n : Int) * sign (b i) := by
    have he : (fun j => column w b j (w i)) = (fun _ : Fin n => sign (b i)) := by
      funext j
      unfold column kernel
      rw [agree, Int.mul_left_comm, signSquare, Int.mul_one]
    unfold transform
    rw [he, constantSum, List.length_finRange]
  have value (i : Fin n) :
      transform w b (w i) * transform w b (w i) = (n : Int) * n := by
    rw [atWord, Int.mul_assoc, Int.mul_left_comm (sign (b i)), signSquare, Int.mul_one]
  have positive (x : Word k) : 0 ≤ transform w b x * transform w b x := by
    have h := Int.sq_nonneg (transform w b x)
    rw [Int.pow_succ, Int.pow_one] at h
    exact h
  have h := restrict (fun x => transform w b x * transform w b x) positive w inj
    ((n : Int) * n) value (List.finRange n) (List.nodup_finRange n) (words k)
    (fun i _ => contains (w i))
  rw [List.length_finRange, energy w b inj] at h
  have natural : n * (n * n) ≤ n * 4 ^ k := by
    apply Int.ofNat_le.mp
    exact h
  rcases Nat.eq_zero_or_pos n with e|hn
  · rw [e]
    exact Nat.zero_le _
  · have square := Nat.le_of_mul_le_mul_left natural hn
    have four : 4 ^ k = 2 ^ k * 2 ^ k := Nat.mul_pow 2 2 k
    rw [four] at square
    exact Nat.mul_self_le_mul_self_iff.mp square

section Sharpness

def Extreme (x : Word k) : Prop := ∀ i, x i = 0 ∨ x i = 3

/-- The Boolean prescription is true for an odd number of threes. -/
noncomputable def oddThrees : Word k → Bool :=
  Nat.rec (motive := fun j => Word j → Bool)
    (fun _emptyWord => false) (fun _width b x => if x 0 = 3 then !(b (tail x)) else b (tail x)) k

private theorem oddStep (x : Word (k + 1)) :
    oddThrees x = if x 0 = 3 then !(oddThrees (tail x)) else oddThrees (tail x) := rfl

private theorem stepSign :
    ∀ (a b : Fin 4) (p q : Bool), (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) →
      entry a b * (sign p * sign q) =
        sign (if a = 3 then !p else p) * sign (if b = 3 then !q else q) := by
  decide +kernel

theorem extremeSigns {x y : Word k} (hx : Extreme x) (hy : Extreme y) :
    (-1 : Int) ^ distance x y = sign (oddThrees x) * sign (oddThrees y) := by
  change kernel x y = _
  induction k with
  | zero => rfl
  | succ k ih =>
    have xt : Extreme (tail x) := fun j => hx j.succ
    have yt : Extreme (tail y) := fun j => hy j.succ
    rw [nextEntry, @ih (tail x) (tail y) xt yt, oddStep, oddStep]
    exact stepSign (x 0) (y 0) (oddThrees (tail x)) (oddThrees (tail y)) (hx 0) (hy 0)

private theorem putExtreme {a : Fin 4} {x : Word k} (ha : a = 0 ∨ a = 3) (hx : Extreme x) :
    Extreme (put a x) :=
  Fin.cases (motive := fun i => put a x i = 0 ∨ put a x i = 3) ha (fun i => hx i)

private theorem halves (n : Nat) (i : Fin (n + n)) :
    (∃ p : Fin n, i = p.castAdd n) ∨ (∃ p : Fin n, i = p.natAdd n) :=
  Fin.addCases (m := n) (n := n)
    (motive := fun j => (∃ p : Fin n, j = p.castAdd n) ∨ (∃ p : Fin n, j = p.natAdd n))
    (fun p => .inl ⟨p, rfl⟩) (fun p => .inr ⟨p, rfl⟩) i

private theorem enlarge (inj : ∀ i j, w i = w j → i = j)
    (ran : ∀ x, Extreme x ↔ ∃ i, w i = x) :
    ∃ v : Fin (n + n) → Word (k + 1),
      (∀ i j, v i = v j → i = j) ∧ (∀ x, Extreme x ↔ ∃ i, v i = x) := by
  let v : Fin (n + n) → Word (k + 1) :=
    Fin.addCases (m := n) (n := n) (motive := fun _ => Word (k + 1))
      (fun i => put 0 (w i)) (fun i => put 3 (w i))
  have left (i : Fin n) : v (i.castAdd n) = put 0 (w i) := by
    simp only [v, Fin.addCases_left]
  have right (i : Fin n) : v (i.natAdd n) = put 3 (w i) := by
    simp only [v, Fin.addCases_right]
  refine ⟨v, ?_, ?_⟩
  · intro i j e
    rcases halves n i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
      rcases halves n j with ⟨d,rfl⟩ | ⟨d,rfl⟩
    · rw [left, left] at e
      exact congrArg (Fin.castAdd n) (inj a d (congrArg tail e))
    · rw [left, right] at e
      exact False.elim ((by decide : (0 : Fin 4) ≠ 3) (congrFun e 0))
    · rw [right, left] at e
      exact False.elim ((by decide : (3 : Fin 4) ≠ 0) (congrFun e 0))
    · rw [right, right] at e
      exact congrArg (Fin.natAdd n) (inj a d (congrArg tail e))
  · intro x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := (ran (tail x)).mp (fun j => hx j.succ)
      rcases hx 0 with e|e
      · refine ⟨p.castAdd n, ?_⟩
        rw [left, hp, ← e, recover]
      · refine ⟨p.natAdd n, ?_⟩
        rw [right, hp, ← e, recover]
    · rintro ⟨i, rfl⟩
      rcases halves n i with ⟨p,rfl⟩ | ⟨p,rfl⟩
      · rw [left]
        exact putExtreme (.inl rfl) ((ran _).mpr ⟨p, rfl⟩)
      · rw [right]
        exact putExtreme (.inr rfl) ((ran _).mpr ⟨p, rfl⟩)

private theorem catalogue (k : Nat) :
    ∃ v : Fin (2 ^ k) → Word k,
      (∀ i j, v i = v j → i = j) ∧ (∀ x, Extreme x ↔ ∃ i, v i = x) := by
  induction k with
  | zero =>
    rw [Nat.pow_zero]
    refine ⟨fun _ _ => 0, fun i j _ => Subsingleton.elim i j, ?_⟩
    intro x
    exact ⟨fun _ => ⟨0, funext fun i => Fin.elim0 i⟩, fun _ i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨v, hi, hr⟩ := ih
    rw [Nat.pow_succ, Nat.mul_two]
    exact enlarge v hi hr

/-- Every extreme word occurs exactly once. Its tag is the odd-corner status. -/
theorem sharp (k : Nat) :
    ∃ v : Fin (2 ^ k) → Word k, (∀ i j, v i = v j → i = j) ∧
      (∀ x, Extreme x ↔ ∃ i, v i = x) ∧
      ∀ i j, (-1 : Int) ^ distance (v i) (v j) =
        sign (oddThrees (v i)) * sign (oddThrees (v j)) := by
  obtain ⟨v, hi, hr⟩ := catalogue k
  exact ⟨v, hi, hr, fun i j =>
    extremeSigns ((hr _).mpr ⟨i, rfl⟩) ((hr _).mpr ⟨j, rfl⟩)⟩

end Sharpness
end WatsonTagged
