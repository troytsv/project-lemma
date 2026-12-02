import Chomp

namespace IntervalChomp

/-- A bounded universal check with no certificate for a skipped index. -/
def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && every f n

theorem every_spec {f : Nat → Bool} {n : Nat} (ok : every f n = true) :
    ∀ j < n, f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := Bool.and_eq_true_iff.mp ok
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih h.2 j hj
    · exact h.1

def view (cap bits : Nat) : Set Nat := {i | i < cap ∧ bits.testBit i = true}

def keep (a k m y : Nat) : Bool :=
  !(decide (m ≤ y) && decide ((y-m) % a ≤ (y-m) / a * k))

def validCuts (a k cap : Nat) (cut : Nat → Nat) : Bool :=
  every (fun m => every (fun y => (cut m).testBit y == keep a k m y) cap) cap

theorem cut_view {a k cap m b : Nat} {cut : Nat → Nat} (ha : 0 < a)
    (ok : validCuts a k cap cut = true) (hm : m < cap) :
    view cap (b &&& cut m) = move a k (view cap b) m := by
  ext y
  change (y < cap ∧ (b &&& cut m).testBit y = true) ↔ _
  rw [move_mem_iff, Nat.testBit_and]
  by_cases hy : y < cap
  · have h := every_spec (every_spec ok m hm) y hy
    simp only [beq_iff_eq] at h
    simp [view, hy, h, keep, generated_iff_mod_le ha]
    omega
  · simp [view, hy]

/-- A strategy row stores its board and one packed (reply, earlier row) per opposing move. -/
abbrev Rows := Nat → Nat × Nat

def rowOK (cap rbits stride : Nat) (cut : Nat → Nat) (rows : Rows) (i : Nat) : Bool :=
  let (b, code) := rows i
  every (fun m =>
    if !b.testBit m then true else
      let e := code >>> (stride * m)
      let r := e % (2 ^ rbits)
      let j := (e % (2 ^ stride)) >>> rbits
      let child := b &&& cut m
      decide (r < cap) && child.testBit r && decide (j < i) &&
        ((rows j).1 == (child &&& cut r))) cap

theorem row_losing {a k cap rbits stride last : Nat} {cut : Nat → Nat} {rows : Rows}
    (ha : 0 < a) (cuts : validCuts a k cap cut = true)
    (valid : ∀ i ≤ last, rowOK cap rbits stride cut rows i = true) :
    ∀ i ≤ last, Losing a k (view cap (rows i).1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    apply Losing.intro
    intro m hm
    have h := valid i hi
    simp only [rowOK] at h
    have q := every_spec h m hm.1
    simp only [hm.2, Bool.not_true, Bool.false_eq_true, ite_false,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at q
    obtain ⟨⟨⟨hr, hb⟩, hj⟩, hboard⟩ := q
    rw [← cut_view ha cuts hm.1]
    refine ⟨_, ⟨hr, hb⟩, ?_⟩
    rw [← cut_view ha cuts hr, ← hboard]
    exact ih _ hj (by omega)

def initialOK (a k cap opening root : Nat) : Bool :=
  every (fun y => root.testBit y ==
    (decide (0 < y) && decide (y % a ≤ y / a * k) && keep a k opening y)) cap

theorem strategy_sound {a k cap rbits stride last opening : Nat}
    {cut : Nat → Nat} {rows : Rows} (ha : 0 < a) (hk : 0 < k)
    (bound : opening + a * a ≤ cap)
    (legal : opening ∈ Available a k)
    (init : initialOK a k cap opening (rows last).1 = true)
    (cuts : validCuts a k cap cut = true)
    (checked : ∀ i ≤ last, rowOK cap rbits stride cut rows i = true) :
    opening ∈ Available a k ∧ Losing a k (move a k (Available a k) opening) := by
  refine ⟨legal, ?_⟩
  have root : view cap (rows last).1 = move a k (Available a k) opening := by
    apply opening_view ha hk bound
    intro y hy
    have h := every_spec init y hy
    simp only [beq_iff_eq] at h
    simp [h, move_mem_iff, Available, generated_iff_mod_le ha, keep]
    omega
  rw [← root]
  exact row_losing ha cuts checked last (by rfl)

end IntervalChomp
