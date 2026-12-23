module

public import Lemma027.Book

@[expose] public section

namespace SmallSeven.Machine

theorem tExt {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) : total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (by intro i hi; exact h i (by omega)), h n (by omega)]

theorem tSelf (a n : Nat) : total (fun _ => a) n = n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

theorem tAdd (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem tLeft (c : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => c * f i) n = c * total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih, Nat.mul_add]

theorem tRight (f : Nat → Nat) (c n : Nat) :
    total (fun i => f i * c) n = total f n * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih, Nat.add_mul]

theorem tLE {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i ≤ g i) : total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total, total]
    exact Nat.add_le_add (ih (by intro i hi; exact h i (by omega))) (h n (by omega))

theorem tMono (f : Nat → Nat) {n m : Nat} (le : n ≤ m) : total f n ≤ total f m := by
  induction m with
  | zero => have : n = 0 := by omega
            subst n; exact Nat.le_refl _
  | succ m ih =>
    by_cases eq : n = m + 1
    · subst n; exact Nat.le_refl _
    rw [total]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem tCross (f : Nat → Nat → Nat) (n m : Nat) :
    total (fun i => total (f i) m) n = total (fun j => total (fun i => f i j) n) m := by
  induction n with
  | zero => simp only [total, tSelf, Nat.mul_zero]
  | succ n ih =>
    rw [total, ih]
    exact (tAdd _ _ _).symm

theorem spike (a c n : Nat) :
    total (fun i => if i = a then c else 0) n = if a < n then c else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih]; split <;> split <;> split <;> omega

def flip (a b i : Nat) := if i = a then b else if i = b then a else i

theorem flip_lt {a b i n : Nat} (ha : a < n) (hb : b < n) (hi : i < n) :
    flip a b i < n := by unfold flip; split; exact hb; split <;> assumption

theorem tFlip {a b n : Nat} (ha : a < n) (hb : b < n) (f : Nat → Nat) :
    total (fun i => f (flip a b i)) n = total f n := by
  by_cases h : a = b
  · subst b
    exact tExt (by intro i _; by_cases k : i = a <;> simp [flip, k])
  have e : total (fun i => f (flip a b i) + (if i = a then f a else 0) + (if i = b then f b else 0)) n =
      total (fun i => f i + (if i = a then f b else 0) + (if i = b then f a else 0)) n := by
    apply tExt; intro i _
    by_cases u : i = a
    · subst i; simp [flip,h,Nat.add_comm]
    by_cases v : i = b
    · subst i; simp [flip,u,Nat.add_comm]
    simp [flip,u,v]
  simp only [tAdd, spike, ha, hb, ↓reduceIte] at e
  omega

theorem bit_prod (p q i : Nat) : bit (p &&& q) i = bit p i * bit q i := by
  unfold bit
  rw [Nat.testBit_and]
  cases p.testBit i <;> cases q.testBit i <;> rfl

theorem bit_le (p i : Nat) : bit p i ≤ 1 := by
  unfold bit
  cases p.testBit i <;> decide

theorem meetSelf (p : Nat) : meet p p = count p := by simp [meet]

theorem meetLE (p q : Nat) : meet p q ≤ count p := by
  apply tLE
  intro i _
  rw [bit_prod]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (bit_le _ _)) (Nat.le_of_eq (Nat.mul_one _))

theorem meetComm (p q : Nat) : meet p q = meet q p := by rw [meet, meet, Nat.and_comm]

structure Good (X : Nat → Nat) : Prop where
  bound : ∀ i < 23, X i < 32768
  min : ∀ i < 23, 4 ≤ count (X i)
  pair : ∀ i < 23, ∀ j < 23, 1 ≤ meet (X i) (X j)
  cap : ∀ j < 15, total (fun i => bit (X i) j) 23 = 7

def Matches (X : Nat → Nat) (n w : Nat) : Prop :=
  ∀ i < n, X i = row w i ∧ count (X i) = 4

def Live (n w : Nat) : Prop :=
  n ≤ 23 ∧ ∃ X, Good X ∧ Matches X n w

theorem totalCount {X : Nat → Nat} (g : Good X) : total (fun i => count (X i)) 23 = 105 := by
  unfold count
  rw [tCross (fun i => bit (X i))]
  exact (tExt g.cap).trans (tSelf 7 15)

theorem totalMeet {X : Nat → Nat} (g : Good X) (p : Nat) :
    total (fun i => meet p (X i)) 23 = count p * 7 := by
  unfold meet count
  rw [tCross (fun i => bit (p &&& X i)), ← tRight]
  apply tExt; intro j hj
  simp only [bit_prod,tLeft,g.cap j hj]

def excess (X : Nat → Nat) (p i : Nat) := meet p (X i) - 1

theorem budget {X : Nat → Nat} (g : Good X) {i : Nat} (hi : i < 23) (lo : count (X i) = 4) :
    total (excess X (X i)) 23 = 5 := by
  have H : total (fun j => excess X (X i) j + 1) 23 = total (fun j => meet (X i) (X j)) 23 :=
    tExt (by intro j hj; exact Nat.sub_add_cancel (g.pair i hi j hj))
  rw [tAdd, tSelf, totalMeet g, lo] at H
  omega

end SmallSeven.Machine
