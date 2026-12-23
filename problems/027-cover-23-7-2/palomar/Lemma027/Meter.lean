module

public import Lemma027.Planes

@[expose] public section

namespace SmallSeven.Machine

theorem old_exact {X n w p} (g : Good X) (hn : n ≤ 23) (h : Matches X n w)
    (size : count p = 4) {k} (hk : k ≤ n) :
    old w (hits p 15) k = total (excess X p) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [old, ih (by omega), total, ← (h k hk).1,excess]
    have a := testMeet p (g.bound k (by omega))
    have le := meetLE p (X k)
    have calcBit (b : Bool) (t : Nat) (hb : b = true ↔ meet p (X k) ≥ t) :
        b.toNat = if meet p (X k) ≥ t then 1 else 0 := by
      simp only [← hb]; cases b <;> rfl
    rw [calcBit _ _ a.two,calcBit _ _ a.three,calcBit _ _ a.four]
    split <;> split <;> split <;> omega

theorem t_extra {f : Nat → Nat} {n j m} (h : n ≤ j) (hj : j < m) :
    total f n + f j ≤ total f m :=
  Nat.le_trans (Nat.add_le_add_right (tMono f h) _) (tMono f hj)

theorem legal {X n w} (g : Good X) (hn : n ≤ 23) (h : Matches X n w)
    {j} (j1 : n ≤ j) (j2 : j < 23) {k} (hk : k ≤ n) :
    (budgets n w k).legal.testBit (X j) = true := by
  induction k with
  | zero => exact bitAll (g.bound j j2)
  | succ k ih =>
    obtain ⟨e,lo⟩ := h k hk
    have h1 : k < 23 := by omega
    have a := testMeet (X k) (g.bound j j2)
    have cap := t_extra (f := excess X (X k)) j1 j2
    rw [budget g h1 lo, excess] at cap
    rw [budgets]
    apply drop_true.mpr
    constructor
    · rw [Nat.testBit_and,Bool.and_eq_true,← e]
      exact ⟨ih (by omega),a.one.mpr (g.pair k h1 j j2)⟩
    apply Bool.eq_false_iff.mpr
    intro hb
    rw [← e,old_exact g hn h lo (Nat.le_refl n)] at hb
    have floor := t_extra (f := excess X (X k)) (Nat.le_refl k) hk
    rw [excess,meetSelf,lo] at floor
    split at hb
    · have := a.two.mp hb; omega
    split at hb
    · have := a.three.mp hb; omega
    have := a.four.mp hb; omega

structure Charges (b : Budget) (p t : Nat) : Prop where
  one : b.one.testBit p = true → t ≥ 1
  two : b.two.testBit p = true → t ≥ 2
  three : b.three.testBit p = true → t ≥ 3

theorem charges {X n w} (h : Matches X n w) {p} (hp : p < 32768) {k} (hk : k ≤ n) :
    Charges (budgets n w k) p (total (excess X p) k) := by
  induction k with
  | zero => constructor <;> simp [budgets]
  | succ k ih =>
    specialize ih (by omega)
    have a := testMeet (X k) hp
    have u := ih.one
    have v := ih.two
    have z := ih.three
    rw [budgets, total, excess, meetComm, ← (h k hk).1]
    constructor <;> simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,
      Bool.and_eq_true,a.two,a.three] <;> intro hx
    · rcases hx with hh | hu
      · have := u hh; omega
      omega
    · rcases hx with (hh|hh) | ⟨hh,he⟩
      · have := v hh; omega
      · omega
      have := u hh; omega
    · rcases hx with (hh|⟨hh,he⟩) | ⟨hh,he⟩
      · have := z hh; omega
      · have := v hh; omega
      have := u hh; omega

theorem low_allowed {X n w} (g : Good X) (hn : n ≤ 23) (h : Matches X n w)
    {j} (j1 : n ≤ j) (j2 : j < 23) (lo : count (X j) = 4)
    (ord : (ordered w 14).testBit (X j) = true) : (low n w).testBit (X j) = true := by
  have H := t_extra (f := excess X (X j)) j1 j2
  rw [budget g j2 lo,excess,meetSelf,lo] at H
  have a := charges h (g.bound j j2) (Nat.le_refl n)
  simp only [low,Nat.testBit_and,Bool.and_eq_true,drop_true]
  refine ⟨⟨four_ok (g.bound j j2) lo, legal g hn h j1 j2 (Nat.le_refl n), ?_⟩,ord⟩
  exact Bool.eq_false_iff.mpr (fun e => by have := a.three e; omega)

def Last (X : Nat → Nat) (n : Nat) := ∀ i, n ≤ i → i < 23 → count (X i) ≥ 5

theorem last_range {X n w} (g : Good X) (hn : n ≤ 23) (h : Matches X n w)
    (last : Last X n) {j} (j1 : n ≤ j) (j2 : j < 23) : count (X j) ≤ n - 5 := by
  let f := fun i => count (X i)
  have e : total (fun i => 5 + (if i = j then f j - 5 else 0)) 23 ≤
      total (fun i => f i + (if i < n then 1 else 0)) 23 := by
    apply tLE; intro i hi
    by_cases a : i < n
    · have b : f i = 4 := (h i a).2
      simp [show i ≠ j by omega,a,b]
    have b : f i ≥ 5 := last i (by omega) hi
    by_cases d : i = j
    · subst i; simp [a]; omega
    simp [a,d,b]
  have q {m : Nat} (hm : n ≤ m) : total (fun i => if i < n then 1 else 0) m = n := by
    have base : total (fun i => if i < n then 1 else 0) n = n := by
      rw [tExt (g:=fun _ => 1) (by intro i hi; simp [hi]),tSelf,Nat.mul_one]
    induction m with
    | zero => have : n = 0 := by omega
              subst n; rfl
    | succ m ih =>
      by_cases a : n = m+1
      · exact a ▸ base
      rw [total,ih (by omega)]
      simp [show ¬ m < n by omega]
  have y : total f 23 = 105 := totalCount g
  rw [tAdd,tAdd,spike,tSelf,q hn,y,ite_eq_left j2] at e
  change f j ≤ n-5
  omega

theorem last_few {X n w} (g : Good X) (hn : n ≤ 23) (h : Matches X n w)
    (last : Last X n) (early : n < 10) : False := by
  have := last_range g hn h last (Nat.le_refl _) (by omega)
  have := last n (Nat.le_refl _) (by omega)
  omega

theorem high_allowed {X n w} (g : Good X) (hn : n ≤ 23) (h : Matches X n w)
    (last : Last X n) {j} (j1 : n ≤ j) (j2 : j < 23) : (high n w).testBit (X j) = true := by
  rw [high,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨legal g hn h j1 j2 (Nat.le_refl n),
    high_ok (g.bound j j2) (last j j1 j2) (last_range g hn h last j1 j2)⟩

end SmallSeven.Machine
