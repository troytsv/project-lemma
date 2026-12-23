module

public import Lemma027.Meter

@[expose] public section

namespace SmallSeven.Machine

theorem iExt {f g : Nat → Int} {n : Nat} (h : ∀ i < n, f i = g i) :
    isum f n = isum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [isum, isum, ih (by intro i hi; exact h i (by omega)), h n (by omega)]

theorem iConst (a : Int) (n : Nat) : isum (fun _ => a) n = n*a := by
  induction n with
  | zero => simp [isum]
  | succ n ih => simp [isum, ih, Int.add_mul]

theorem iAdd (f g : Nat → Int) (n : Nat) :
    isum (fun i => f i + g i) n = isum f n + isum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [isum, ih]; omega

theorem iLeft (c : Int) (f : Nat → Int) (n : Nat) :
    isum (fun i => c * f i) n = c * isum f n := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum, isum, ih, Int.mul_add]

theorem iCross (f : Nat → Nat → Int) (n m : Nat) :
    isum (fun i => isum (f i) m) n = isum (fun j => isum (fun i => f i j) n) m := by
  induction n with
  | zero => simp only [isum, iConst, Int.mul_zero]
  | succ n ih =>
    rw [isum, ih]
    exact (iAdd _ _ _).symm

theorem allocated (s : Nat → Bool) (a : Int) (n : Nat) :
    isum (fun i => if s i then a else 0) n = (total (fun i => (s i).toNat) n : Int)*a := by
  induction n with
  | zero => simp [isum,total]
  | succ n ih =>
    rw [isum, total, ih,Int.natCast_add,Int.add_mul]
    cases s n <;> simp

theorem spent {X n w} (g : Good X) (h : Matches X n w) (v : Price) :
    demand n w v = isum (fun i => cost v (X i)) 23 - isum (fun i => cost v (X i)) n := by
  have A : isum (fun i => cost v (X i)) 23 = 23*v.1 + 7*isum (rate v) 15 := by
    unfold cost
    rw [iAdd, iConst, iCross (fun i j => if (X i).testBit j then rate v j else 0), ← iLeft]
    congr 1
    apply iExt
    intro j hj
    rw [allocated (fun i => (X i).testBit j)]
    have := g.cap j hj
    unfold bit at this
    rw [this]
    rfl
  have B : isum (fun i => cost v (X i)) n = isum (fun i => cost v (row w i)) n :=
    iExt (by intro i hi; rw [(h i hi).1])
  rw [A,B,demand]

theorem remainder {f : Nat → Int} {n j m : Nat} {c : Int}
    (hn : n ≤ m) (hj : n ≤ j) (h : ∀ i, n ≤ i → i < m → f i ≤ if i = j then c else 0) :
    isum f m - isum f n ≤ if j < m then c else 0 := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst n; simp
  | succ m ih =>
    by_cases he : n = m+1
    · rw [←he]; simp [show ¬j < n by omega]
    specialize ih (by omega) (by intro i h1 h2; exact h i h1 (by omega))
    have last := h m (by omega) (by omega)
    rw [isum]
    split at ih <;> split at last <;> split <;> omega

theorem zeroCount : count 0 = 0 := by decide
theorem common {X} (g : Good X) {i j} (hi : i < 23) (hj : j < 23) :
    X i &&& X j ≠ 0 := by
  intro hz
  have H := g.pair i hi j hj
  unfold meet at H; rw [hz,zeroCount] at H
  omega

theorem reject {X n w} (g : Good X) (h : Matches X n w) (hn : n ≤ 23)
    {ps vs v}
    (avail : ∀ i, n ≤ i → i < 23 → X i ∈ ps)
    (payable : pay n w ps vs v = true) : False := by
  induction vs generalizing ps with
  | nil =>
    rw [pay,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at payable
    obtain ⟨price,each⟩ := payable
    rw [spent g h v] at price
    have r := remainder (f := fun i => cost v (X i)) (j:=23) (c:=0) hn hn
      (by intro i hi h1; simpa using each _ (avail i hi h1))
    omega
  | cons step tail ih =>
    obtain ⟨x,y⟩ := step
    rw [pay,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at payable
    obtain ⟨⟨price,each⟩,rest⟩ := payable
    rw [spent g h y] at price
    apply ih _ rest
    intro j hj h1
    refine List.mem_filter.mpr ⟨avail j hj h1,?_⟩
    apply bne_iff_ne.mpr
    intro e
    subst x
    have r := remainder (f := fun i => cost y (X i)) (j:=j) (c:=cost y (X j)) hn hj (by
      intro i hi h2
      by_cases same : i = j
      · simp [same]
      have a := each _ (avail i hi h2)
      simpa [same,common g h2 h1] using a)
    rw [ite_eq_left h1] at r
    omega

theorem unpack {ps p} (h : (pack ps).testBit p = true) : p ∈ ps := by
  induction ps with
  | nil => simp [pack] at h
  | cons q qs ih =>
    simp only [pack,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with rfl|h
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih h)

theorem noLast {X n w} (g : Good X) (hn : n ≤ 23) (h : Matches X n w)
    (last : Last X n) (s : Stop n w) : False := by
  cases s with
  | few early => exact last_few g hn h last early
  | many ps vs v _ ok =>
    rw [finish,Bool.and_eq_true,beq_iff_eq] at ok
    apply reject g h hn _ ok.2
    intro i hi h2
    exact unpack (drop_sub ok.1 (high_allowed g hn h last hi h2))

end SmallSeven.Machine
