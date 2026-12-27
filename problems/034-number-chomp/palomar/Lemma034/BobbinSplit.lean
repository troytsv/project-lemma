module

public import Lemma034.BobbinWords

@[expose] public section

namespace Chomp.Loom.Bobbin

def eraseAll (n : Nat) : List Nat → List Nat
  | [] => []
  | i :: xs => if i = n then eraseAll n xs else i :: eraseAll n xs

theorem eraseAll_length (n : Nat) (xs : List Nat) :
    (eraseAll n xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [eraseAll, List.length_cons]
    split
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

theorem eraseAll_lt {n : Nat} (xs : List Nat) (h : ∀ i ∈ xs, i < n+1) :
    ∀ i ∈ eraseAll n xs, i < n := by
  induction xs with
  | nil => simp [eraseAll]
  | cons j xs ih =>
    have old := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [eraseAll]
    split
    · exact old
    next ne =>
      intro i hi
      rcases List.mem_cons.mp hi with e | tail
      · have hj := h j List.mem_cons_self
        omega
      · exact old i tail

def push (f : Nat → Nat) (n x i : Nat) : Nat :=
  if i = n then x else f i

theorem split_nat (n x : Nat) (f : Nat → Nat) (xs : List Nat) :
    (xs.map (push f n x)).sum = xs.count n * x + ((eraseAll n xs).map f).sum := by
  induction xs with
  | nil => simp [eraseAll]
  | cons i xs ih =>
    rw [List.map_cons, List.sum_cons, ih, eraseAll]
    by_cases h : i = n
    · subst i
      rw [List.count_cons_self, Nat.succ_mul, ite_eq_left rfl, push, ite_eq_left rfl]
      omega
    · rw [List.count_cons_of_ne h, ite_eq_right h, push, ite_eq_right h, List.map_cons,
        List.sum_cons]
      omega

theorem split_int (n : Nat) (h : Nat → Int) (xs : List Nat) :
    (xs.map h).sum = (xs.count n : Int) * h n + ((eraseAll n xs).map h).sum := by
  induction xs with
  | nil => simp [eraseAll]
  | cons i xs ih =>
    rw [List.map_cons, List.sum_cons, ih, eraseAll]
    by_cases e : i = n
    · subst i
      rw [List.count_cons_self, ite_eq_left rfl, Int.natCast_add, Int.natCast_one,
        Int.add_mul, Int.one_mul]
      omega
    · rw [List.count_cons_of_ne e, ite_eq_right e, List.map_cons, List.sum_cons]
      omega

def block (u v a b : Nat) : Nat :=
  if v < u then (b-a)/(u-v) else (a-b)/(v-u)

theorem block_lt {u v a b x : Nat} (h : v < u) (e : u*x+a = v*x+b) :
    (b-a)/(u-v) = x := by
  have eq : b-a = (u-v)*x := by rw [Nat.sub_mul]; omega
  rw [eq, Nat.mul_div_cancel_left _ (by omega)]

theorem block_sound {u v a b x : Nat} (hne : x ≠ block u v a b)
    (e : u*x+a = v*x+b) : u = v ∧ a = b := by
  have same : u = v := by
    unfold block at hne
    split at hne
    next h => exact False.elim (hne (block_lt h e).symm)
    next h =>
      by_cases hv : u < v
      · exact False.elim (hne (block_lt hv e.symm).symm)
      · omega
  exact ⟨same, by subst u; omega⟩

def forbid (f : Nat → Nat) (n : Nat) (a b : List Nat) : Nat :=
  block (a.count n) (b.count n) ((eraseAll n a).map f).sum ((eraseAll n b).map f).sum

def forbidden (f : Nat → Nat) (n : Nat) : List Nat :=
  batch (forbid f n) (words (n+1) 24) (words (n+1) 24)

theorem forbidden_length (f : Nat → Nat) (n : Nat) :
    (forbidden f n).length ≤ (n+2)^48 := by
  rw [forbidden, batch_length]
  have bound := words_length (n+1) 24
  exact Nat.le_trans (Nat.mul_le_mul bound bound) (Nat.le_of_eq (Nat.pow_add (n+2) 24 24).symm)

theorem preserve {n x : Nat} (f : Names n) (fresh : x ∉ forbidden f.val n)
    (a b : List Nat) (la : a.length ≤ 24) (lb : b.length ≤ 24)
    (ha : ∀ i ∈ a, i < n+1) (hb : ∀ i ∈ b, i < n+1)
    (eq : (a.map (push f.val n x)).sum = (b.map (push f.val n x)).sum)
    (h : Nat → Int) : (a.map h).sum = (b.map h).sum := by
  have ne : x ≠ forbid f.val n a b := by
    intro ex
    apply fresh
    rw [ex]
    exact mem_batch (forbid f.val n) (words_mem a la ha) (words_mem b lb hb)
  rw [split_nat, split_nat] at eq
  obtain ⟨same, prior⟩ := block_sound ne eq
  have old := f.free (eraseAll n a) (eraseAll n b)
    (Nat.le_trans (eraseAll_length _ _) la) (Nat.le_trans (eraseAll_length _ _) lb)
    (eraseAll_lt a ha) (eraseAll_lt b hb) prior h
  rw [split_int n h a, split_int n h b, same, old]

end Chomp.Loom.Bobbin
