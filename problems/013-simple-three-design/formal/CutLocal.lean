import BisectionMoments

namespace Design16.CutLocal

def orientedWeight (h0 h1 h3 h6 h7 : ℤ) : ℤ :=
  176 * (h0 * (h0 - 1) / 2) + 21 * h0 * h1 - 8 * h0 * h3 -
    78 * h0 * h7 - 12 * (h1 * (h1 - 1) / 2) + 5 * h1 * h6

def score (h0 h1 h3 h4 h6 h7 : ℤ) : ℤ :=
  16 + 300 * (h0 + h7) - 8 * (h1 + h6) +
    orientedWeight h0 h1 h3 h6 h7 + orientedWeight h7 h6 h4 h1 h0

private def middle (a b c d : ℤ) : ℤ := 24 + 20*a + 6*b - 4*c - 15*d
private def lower (a b c d : ℤ) : ℤ := 16 - 10*a - 4*b + c + 4*d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finiteCheck : ∀ (a d : Fin 5) (b c : Fin 11),
    0 ≤ lower a.val b.val c.val d.val →
    0 ≤ lower d.val c.val b.val a.val →
    0 ≤ middle a.val b.val c.val d.val →
    0 ≤ middle d.val c.val b.val a.val →
    score a.val b.val (middle a.val b.val c.val d.val)
      (middle d.val c.val b.val a.val) c.val d.val ≤
      (if a.val + d.val = 0 ∧ b.val ≤ 1 ∧ c.val ≤ 1 then 16 else 0) := by decide

theorem local_score (a b h2 h3 h4 h5 c d : ℕ)
    (m0 : a+b+h2+h3+h4+h5+c+d = 80)
    (m1 : b+2*h2+3*h3+4*h4+5*h5+6*c+7*d = 280)
    (m2 : h2+3*h3+6*h4+10*h5+15*c+21*d = 392)
    (m3 : h3+4*h4+10*h5+20*c+35*d = 280) :
    score a b h3 h4 c d ≤ (if a+d=0 ∧ b≤1 ∧ c≤1 then 16 else 0) := by
  have ha : a < 5 := by omega
  have hd : d < 5 := by omega
  have hb : b < 11 := by omega
  have hc : c < 11 := by omega
  have e2 : lower a b c d = h2 := by unfold lower; omega
  have e3 : middle a b c d = h3 := by unfold middle; omega
  have e4 : middle d c b a = h4 := by unfold middle; omega
  have e5 : lower d c b a = h5 := by unfold lower; omega
  have h := finiteCheck ⟨a,ha⟩ ⟨d,hd⟩ ⟨b,hb⟩ ⟨c,hc⟩
  change 0 ≤ lower a b c d → 0 ≤ lower d c b a →
    0 ≤ middle a b c d → 0 ≤ middle d c b a → _ at h
  rw [e2,e3,e4,e5] at h
  exact h (by omega) (by omega) (by omega) (by omega)


open Design16.Bisection in
theorem physical_local_score (D : Family) (hd : Design D) (A : Points) (hA : A.card = 8) :
    score (hist D A 0) (hist D A 1) (hist D A 3) (hist D A 4)
      (hist D A 6) (hist D A 7) ≤
      (if hist D A 0 + hist D A 7 = 0 ∧ hist D A 1 ≤ 1 ∧ hist D A 6 ≤ 1 then 16 else 0) := by
  have e0 := localMoment D hd A (t:=0) (by decide)
  have e1 := localMoment D hd A (t:=1) (by decide)
  have e2 := localMoment D hd A (t:=2) (by decide)
  have e3 := localMoment D hd A (t:=3) (by decide)
  simp [Finset.sum_range_succ, hA, Nat.choose] at e0 e1 e2 e3
  change _ = 80 at e0
  change _ = 280 at e1
  change _ = 392 at e2
  change _ = 280 at e3
  apply local_score (h2 := hist D A 2) (h5 := hist D A 5) <;> omega

end Design16.CutLocal
