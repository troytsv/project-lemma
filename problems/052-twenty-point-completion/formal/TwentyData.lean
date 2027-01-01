import TwentyCap

namespace Twenty

/- Bit i of a mask selects the actual point i. All comparisons below concern
   the decoded finsets, including the test for distinct rows. -/
private def maskRow (n : ℕ) : Row :=
  Finset.univ.filter fun i : Fin 20 => n.testBit i.val = true

private theorem mem_maskRow {i : Fin 20} {n : ℕ} :
    i ∈ maskRow n ↔ n.testBit i.val = true := by
  simp only [maskRow, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mask_inter (m n : ℕ) :
    maskRow m ∩ maskRow n = maskRow (m &&& n) := by
  apply Finset.ext
  intro i
  simp only [Finset.mem_inter, mem_maskRow, Nat.testBit_and, Bool.and_eq_true_iff]

/- Clearing the lowest set bit loses at most one point, even on masks
   containing bits outside the board. This avoids scanning all twenty
   labels anew for each pair of rows. -/
private def stripBit (n : ℕ) : ℕ := n &&& (n - 1)

private theorem half_same {n : ℕ} (h : n.testBit 0 = true) :
    (n - 1) / 2 = n / 2 := by
  have hodd := Nat.mod_two_eq_one_iff_testBit_zero.mpr h
  omega

private theorem unique_drop (i j n : ℕ)
    (hi : n.testBit i = true) (ni : (n - 1).testBit i ≠ true)
    (hj : n.testBit j = true) (nj : (n - 1).testBit j ≠ true) :
    i = j := by
  induction i generalizing j n with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.testBit_succ] at hj nj
      rw [half_same hi] at nj
      exact (nj hj).elim
  | succ i ih =>
    cases j with
    | zero =>
      rw [Nat.testBit_succ] at hi ni
      rw [half_same hj] at ni
      exact (ni hi).elim
    | succ j =>
      rw [Nat.testBit_succ] at hi ni hj nj
      have ne : (n - 1) / 2 ≠ n / 2 := by
        intro e
        rw [e] at ni
        exact ni hi
      have step : (n - 1) / 2 = n / 2 - 1 := by omega
      rw [step] at ni nj
      exact congrArg Nat.succ (ih j (n / 2) hi ni hj nj)

private theorem strip_bound (n : ℕ) :
    (maskRow n).card ≤ (maskRow (stripBit n)).card + 1 := by
  have lost : ∀ i ∈ maskRow n \ maskRow (stripBit n),
      n.testBit i.val = true ∧ (n - 1).testBit i.val ≠ true := by
    intro i h
    obtain ⟨old, gone⟩ := Finset.mem_sdiff.mp h
    have hi := mem_maskRow.mp old
    refine ⟨hi, fun h' => gone (mem_maskRow.mpr ?_)⟩
    exact (Nat.testBit_and n (n - 1) i.val).trans (Bool.and_eq_true_iff.mpr ⟨hi, h'⟩)
  have atMost : (maskRow n \ maskRow (stripBit n)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨a, b⟩ := lost i hi
    obtain ⟨c, d⟩ := lost j hj
    exact Fin.ext (unique_drop i.val j.val n a b c d)
  have split : (maskRow n).card ≤
      (maskRow n \ maskRow (stripBit n)).card + (maskRow (stripBit n)).card :=
    Finset.card_le_card_sdiff_add_card
  omega

private theorem meet_bound {m n : ℕ} (h : stripBit (stripBit (m &&& n)) = 0) :
    (maskRow m ∩ maskRow n).card ≤ 2 := by
  rw [mask_inter]
  have a := strip_bound (m &&& n)
  have b := strip_bound (stripBit (m &&& n))
  have z : (maskRow 0).card = 0 := by decide +kernel
  rw [h, z] at b
  omega

private def rowSet (l : List ℕ) : Family := (l.map maskRow).toFinset

private theorem mem_rowSet {l : List ℕ} {B : Row} :
    B ∈ rowSet l ↔ ∃ n ∈ l, maskRow n = B := by
  rw [rowSet, List.mem_toFinset, List.mem_map]

private def ValidRows (l : List ℕ) : Prop :=
  (rowSet l).card = l.length ∧ Packing (rowSet l)

private theorem add_row (x : ℕ) (l : List ℕ) (rest : ValidRows l)
    (six : (maskRow x).card = 6)
    (few : ∀ y ∈ l, stripBit (stripBit (x &&& y)) = 0) :
    ValidRows (x :: l) := by
  obtain ⟨count, size, meet⟩ := rest
  have cap : ∀ B ∈ rowSet l, (maskRow x ∩ B).card ≤ 2 := by
    intro B hb
    obtain ⟨y, hy, rfl⟩ := mem_rowSet.mp hb
    exact meet_bound (few y hy)
  have fresh : maskRow x ∉ rowSet l := by
    intro hx
    have bad := cap _ hx
    rw [Finset.inter_self, six] at bad
    exact (by decide : ¬ (6 : ℕ) ≤ 2) bad
  have ins : rowSet (x :: l) = insert (maskRow x) (rowSet l) := by
    simp only [rowSet, List.map_cons, List.toFinset_cons]
  rw [ValidRows, ins, Packing]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem fresh, count, List.length_cons]
  · intro B hb
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact six
    · exact size B h
  · intro B hb D hd ne
    rcases Finset.mem_insert.mp hb with rfl | b
    · rcases Finset.mem_insert.mp hd with rfl | d
      · exact (ne rfl).elim
      · exact cap D d
    · rcases Finset.mem_insert.mp hd with rfl | d
      · rw [Finset.inter_comm]
        exact cap B b
      · exact meet B b D d ne

/- Each new row is checked against every later row and the whole suffix.
   In particular, the 36 common rows need only one joint test. -/
private noncomputable def checkPrefix (tail : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => Bool) true (fun x xs rest =>
    decide ((maskRow x).card = 6) &&
      (((xs ++ tail).all fun y => decide (stripBit (stripBit (x &&& y)) = 0)) && rest))

private theorem prepend (tail xs : List ℕ) (start : ValidRows tail)
    (test : checkPrefix tail xs = true) : ValidRows (xs ++ tail) := by
  induction xs with
  | nil => exact start
  | cons x xs ih =>
    change (decide ((maskRow x).card = 6) &&
      (((xs ++ tail).all fun y => decide (stripBit (stripBit (x &&& y)) = 0)) &&
       checkPrefix tail xs)) = true at test
    simp only [Bool.and_eq_true_iff, List.all_eq_true, decide_eq_true_eq] at test
    exact add_row x (xs ++ tail) (ih test.2.2) test.1 test.2.1

private theorem checked_rows (xs : List ℕ) (test : checkPrefix [] xs = true) :
    ValidRows xs := by
  have start : ValidRows [] := by simp [ValidRows, rowSet, Packing]
  have h := prepend [] xs start test
  rw [List.append_nil] at h
  exact h

/- Groups 1 through 5 run from the low to the high hex digit. In each
   four-point group the coordinates are 00,01,10,11. The three directions
   use complementary digits 3/c, 5/a, 9/6 for fibres 0/1 respectively.
   With the other groups ordered a < b < c < d, the pairs ab|cd, ac|bd,
   ad|bc select these directions in that order.
   The odd strings per support are 100,010,001,111, in that order. -/
private def commonRows : List ℕ := [
  0x0305a, 0x030a5, 0x0c055, 0x0c0aa, -- 124
  0x30096, 0x30069, 0xc0099, 0xc0066, -- 125
  0x05506, 0x05a09, 0x0a509, 0x0aa06, -- 134
  0x5090a, 0x50605, 0xa0905, 0xa060a, -- 135
  0x9900c, 0x96003, 0x69003, 0x6600c, -- 145
  0x09960, 0x09690, 0x06990, 0x06660, -- 234
  0x905a0, 0x90a50, 0x60550, 0x60aa0, -- 235
  0x550c0, 0x5a030, 0xa5030, 0xaa0c0, -- 245
  0x33c00, 0x3c300, 0xc3300, 0xccc00] -- 345

private def odd123 : List ℕ := [0x0033c, 0x003c3, 0x00c33, 0x00ccc]
private def even123 : List ℕ := [0x00333, 0x003cc, 0x00c3c, 0x00cc3]

def plainCode : Family := rowSet (odd123 ++ commonRows)
def mixedCode : Family := rowSet (even123 ++ commonRows)

private theorem common_valid : ValidRows commonRows :=
  checked_rows commonRows (by decide +kernel)

theorem common_lower : 36 ≤ (mixedCode ∩ plainCode).card := by
  have sub : rowSet commonRows ⊆ mixedCode ∩ plainCode := by
    intro B hb
    obtain ⟨n, hn, rfl⟩ := mem_rowSet.mp hb
    exact Finset.mem_inter.mpr
      ⟨mem_rowSet.mpr ⟨n, List.mem_append.mpr (Or.inr hn), rfl⟩,
       mem_rowSet.mpr ⟨n, List.mem_append.mpr (Or.inr hn), rfl⟩⟩
  have count := Finset.card_le_card sub
  rw [common_valid.1] at count
  exact count

theorem plain_opt : Opt plainCode := by
  have ok := prepend commonRows odd123 common_valid (by decide +kernel)
  exact ⟨ok.1.trans (by rfl), ok.2⟩

theorem mixed_opt : Opt mixedCode := by
  have ok := prepend commonRows even123 common_valid (by decide +kernel)
  exact ⟨ok.1.trans (by rfl), ok.2⟩

theorem plain_test : HasOddTest plainCode := by
  have check : (odd123 ++ commonRows).all
      (fun n => decide ((maskRow (n &&& 0x11111)).card % 2 = 0)) = true := by
    decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at check
  have origins : maskRow 0x11111 = ({0, 4, 8, 12, 16} : Row) := by
    apply Finset.ext
    decide +kernel
  refine ⟨{0, 4, 8, 12, 16}, by decide +kernel, ?_⟩
  intro B hb
  change B ∈ rowSet (odd123 ++ commonRows) at hb
  obtain ⟨n, hn, rfl⟩ := mem_rowSet.mp hb
  rw [← origins, mask_inter]
  exact check n hn

/- The 000 row on 123 and the 100 rows on 124,125,134,135,145.
   Counts in group 1 are 1,5,3,3 and in each other group 3,1,1,1. -/
private def selected : List ℕ :=
  [0x00333, 0x0305a, 0x30096, 0x05506, 0x5090a, 0x9900c]

theorem mixed_sum : AllSum mixedCode := by
  refine ⟨rowSet selected, ?_, ?_⟩
  · have sub : selected.all (fun n => decide (n ∈ even123 ++ commonRows)) = true := by
      decide +kernel
    simp only [List.all_eq_true, decide_eq_true_eq] at sub
    intro B hb
    obtain ⟨n, hn, rfl⟩ := mem_rowSet.mp hb
    change maskRow n ∈ rowSet (even123 ++ commonRows)
    exact mem_rowSet.mpr ⟨n, sub n hn, rfl⟩
  · have ok := checked_rows selected (by decide +kernel)
    have nd : (selected.map maskRow).Nodup := by
      rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup,
        Multiset.coe_card, List.length_map]
      exact ok.1
    have counts : ∀ i : Fin 20,
        (selected.map maskRow).countP (fun B => decide (i ∈ B)) % 2 = 1 := by
      decide +kernel
    intro i
    rw [rowSet, nd.card_eq_countP]
    exact counts i

/- Replacing only 111 by 000 on 123 keeps forty rows. The new row and
   100 share all four points 4,5,8,9. Switching the whole quartet works. -/
private theorem clash123 {C : Family} (h₀ : maskRow 0x00333 ∈ C)
    (h₁ : maskRow 0x0033c ∈ C) : ¬ Packing C := by
  have clash : (maskRow 0x00333 ∩ maskRow 0x0033c).card = 4 := by
    rw [mask_inter]
    decide +kernel
  intro hp
  have ne : maskRow 0x00333 ≠ maskRow 0x0033c := by
    intro e
    rw [e, Finset.inter_self, hp.1 _ h₁] at clash
    exact (by decide : (6 : ℕ) ≠ 4) clash
  have bad := hp.2 _ h₀ _ h₁ ne
  rw [clash] at bad
  exact (by decide : ¬ (4 : ℕ) ≤ 2) bad

example : ¬ Packing (rowSet ([0x00333, 0x0033c, 0x003c3, 0x00c33] ++ commonRows)) := by
  apply clash123
  · exact mem_rowSet.mpr ⟨0x00333, by decide +kernel, rfl⟩
  · exact mem_rowSet.mpr ⟨0x0033c, by decide +kernel, rfl⟩


/- Keep the 36 common rows, but use 000 and 111 on 123. Their masks are
   disjoint and cover labels 0 through 11. Outside those labels the full
   star of plainCode survives. -/
def blocked : Family := rowSet ([0x00333, 0x00ccc] ++ commonRows)

private theorem blocked_valid : ValidRows ([0x00333, 0x00ccc] ++ commonRows) :=
  prepend commonRows [0x00333, 0x00ccc] common_valid (by decide +kernel)

theorem blocked_size : blocked.card = 38 :=
  blocked_valid.1.trans (by rfl)

theorem blocked_packing : Packing blocked := blocked_valid.2

private theorem plain_star_size (x : Fin 20) : (through plainCode x).card = 12 := by
  have cap : ∀ y ∈ (Finset.univ : Row), (through plainCode y).card ≤ 12 :=
    fun y _ => (link plain_opt.2 y).1
  have total : (∑ y : Fin 20, (through plainCode y).card) =
      ∑ _ ∈ (Finset.univ : Row), (12 : ℕ) := by
    rw [total_degree plain_opt.2, plain_opt.1, Finset.sum_const, Nat.nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
  exact (Finset.sum_eq_sum_iff_of_le cap).mp total x (Finset.mem_univ x)

private theorem blocked_keeps_star {x : Fin 20}
    (h₀ : x ∉ maskRow 0x00333) (h₁ : x ∉ maskRow 0x00ccc) :
    through plainCode x ⊆ blocked := by
  have cover : odd123.all (fun n => decide (∀ i : Fin 20, i ∈ maskRow n →
      i ∈ maskRow 0x00333 ∨ i ∈ maskRow 0x00ccc)) = true := by
    decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at cover
  intro B hb
  obtain ⟨bc, bx⟩ := mem_through.mp hb
  unfold plainCode at bc
  obtain ⟨n, hn, rfl⟩ := mem_rowSet.mp bc
  rcases List.mem_append.mp hn with a | b
  · exact ((cover n a x bx).elim h₀ h₁).elim
  · unfold blocked
    exact mem_rowSet.mpr ⟨n, List.mem_append.mpr (Or.inr b), rfl⟩

/-- No new row can be adjoined to this packing of 38. -/
theorem blocked_last (D : Row) (h : D ∉ blocked) : ¬ Packing (insert D blocked) := by
  intro hp
  have hd : D ∈ insert D blocked := Finset.mem_insert_self _ _
  have small (B : Row) (hb : B ∈ blocked) : (D ∩ B).card ≤ 2 := by
    have ne : D ≠ B := by
      intro e
      subst B
      exact h hb
    exact hp.2 D hd B (Finset.mem_insert.mpr (Or.inr hb)) ne
  have rem : D \ (D ∩ maskRow 0x00333) ⊆ D ∩ maskRow 0x00ccc := by
    intro x hx
    obtain ⟨xd, away⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_inter.mpr ⟨xd, ?_⟩
    by_contra h₁
    have h₀ : x ∉ maskRow 0x00333 := fun ha => away (Finset.mem_inter.mpr ⟨xd, ha⟩)
    have keep := blocked_keeps_star h₀ h₁
    have fresh : D ∉ through plainCode x := fun t => h (keep t)
    have sub : insert D (through plainCode x) ⊆ through (insert D blocked) x := by
      intro B hb
      rcases Finset.mem_insert.mp hb with rfl | t
      · exact mem_through.mpr ⟨hd, xd⟩
      · exact mem_through.mpr
          ⟨Finset.mem_insert.mpr (Or.inr (keep t)), (mem_through.mp t).2⟩
    have bad := (Finset.card_le_card sub).trans (link hp x).1
    rw [Finset.card_insert_of_notMem fresh, plain_star_size x] at bad
    exact (by decide : ¬ (12 + 1 : ℕ) ≤ 12) bad
  have left : maskRow 0x00333 ∈ blocked := by
    unfold blocked
    exact mem_rowSet.mpr ⟨0x00333, by decide +kernel, rfl⟩
  have right : maskRow 0x00ccc ∈ blocked := by
    unfold blocked
    exact mem_rowSet.mpr ⟨0x00ccc, by decide +kernel, rfl⟩
  have a := small _ left
  have b := (Finset.card_le_card rem).trans (small _ right)
  have split : D.card ≤ (D \ (D ∩ maskRow 0x00333)).card + (D ∩ maskRow 0x00333).card :=
    Finset.card_le_card_sdiff_add_card
  have six := hp.1 D hd
  omega

/- In contrast, delete 100 and 010 from plainCode. At the same size 38
   one can add 010 and then 100, recovering the original forty. -/
example : ∃ C : Family, C.card = 38 ∧ Packing C ∧ maskRow 0x003c3 ∉ C ∧
    Packing (insert (maskRow 0x003c3) C) ∧
    insert (maskRow 0x0033c) (insert (maskRow 0x003c3) C) = plainCode := by
  have a : maskRow 0x0033c ∈ plainCode := by
    unfold plainCode
    exact mem_rowSet.mpr ⟨0x0033c, by decide +kernel, rfl⟩
  have b : maskRow 0x003c3 ∈ plainCode.erase (maskRow 0x0033c) := by
    refine Finset.mem_erase.mpr ⟨by decide +kernel, ?_⟩
    unfold plainCode
    exact mem_rowSet.mpr ⟨0x003c3, by decide +kernel, rfl⟩
  have subpack (C : Family) (s : C ⊆ plainCode) : Packing C :=
    ⟨fun B hb => plain_opt.2.1 B (s hb),
     fun B hb E he => plain_opt.2.2 B (s hb) E (s he)⟩
  refine ⟨(plainCode.erase (maskRow 0x0033c)).erase (maskRow 0x003c3),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem b, Finset.card_erase_of_mem a, plain_opt.1]
  · exact subpack _ (fun _ t => (Finset.mem_erase.mp (Finset.mem_erase.mp t).2).2)
  · intro t
    exact (Finset.mem_erase.mp t).1 rfl
  · rw [Finset.insert_erase b]
    exact subpack _ (fun _ t => (Finset.mem_erase.mp t).2)
  · rw [Finset.insert_erase b, Finset.insert_erase a]

end Twenty
