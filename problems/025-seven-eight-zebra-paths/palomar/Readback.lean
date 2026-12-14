module

public import Final

@[expose] public section


namespace Reader
/-- A path with free endpoints. The board and physical jump are both given here. -/
def visits (h w m : ℕ) :=
  ∃ f : Fin m → Fin h × Fin w, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 = j.val →
    ((f i).1.val - ((f j).1.val : ℤ))^2 + ((f i).2.val - ((f j).2.val : ℤ))^2 = 13

def loss (r : ℕ) := if r=0 then 7 else if r=1 then 7 else if r=2 then 8 else
                    if r=3 then 9 else if r=4 then 8 else 7

theorem checkSeven (n m : ℕ) (hn : 8 ≤ n) :
    (visits 7 n m ↔ m ≤ 6*n) ∧ (visits n 7 m ↔ m ≤ 6*n) :=
  ⟨Splice.exact7 n m hn, Splice.rotated7 n m hn⟩

theorem checkEight (n m : ℕ) (hn : 9 ≤ n) :
    (visits 8 n m ↔ m ≤ 8*n-loss (n%6)) ∧ (visits n 8 m ↔ m ≤ 8*n-loss (n%6)) := by
  change (Physical.existsPath 8 n m ↔ _) ∧ (Physical.existsPath n 8 m ↔ _)
  rw [Splice.exact8 n m hn, Splice.rotated8 n m hn]
  have h := Nat.mod_lt n (show 0<6 by decide)
  interval_cases e : n%6 <;> norm_num [loss] <;> omega

theorem square (m : ℕ) : visits 8 8 m ↔ m ≤ 55 := Splice.board8 m

theorem lastFailure : visits 8 8 55 ∧ ¬visits 8 8 (8*8-loss (8%6)) := by
  rw [square,square]
  decide

theorem original : visits 8 15 111 ∧ ¬visits 8 15 112 := by
  rw [(checkEight 15 111 (by decide)).1,(checkEight 15 112 (by decide)).1]
  decide

theorem nextCase : visits 8 21 159 ∧ ¬visits 8 21 160 := by
  rw [(checkEight 21 159 (by decide)).1,(checkEight 21 160 (by decide)).1]
  decide

theorem asymmetric : visits 7 8 48 ∧ ¬visits 7 8 49 ∧ visits 8 7 48 ∧ ¬visits 8 7 49 := by
  rw [(checkSeven 8 48 (by decide)).1,(checkSeven 8 49 (by decide)).1,
      (checkSeven 8 48 (by decide)).2,(checkSeven 8 49 (by decide)).2]
  decide

#print axioms checkSeven
#print axioms checkEight
#print axioms square
#print axioms original
#print axioms lastFailure
#print axioms nextCase
#print axioms asymmetric
end Reader
