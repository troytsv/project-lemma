import TinyFiveScan

namespace Interval.Rotor.Scan
open Verify

variable {F : Form} {a k b t i j : Nat} {H : Nat → Nat} {B D : Matrix}

theorem follows (ha : Fits F a) (ht : t ≤ F.head)
    (hole : k=1 → i+F.c≤a) (early : k=b → i<t)
    (ok : Good F a k H) (crop : Cropped F a k i b t H)
    (checked : check F k b t B D = true) (hj : j≤a) :
    ∃ r, present F D (stage F a j) r (eval (dfa F B a) k H j 1) (pos F i j) = true := by
  simp only [check,Bool.and_eq_true] at checked
  induction j with
  | zero =>
    rw [stage_zero ha]
    have hb : pos F i 0 < F.c+1 := by simp only [pos, Nat.zero_le, ↓reduceIte]; omega
    exact ⟨_,atEvery checked.1.1 hb⟩
  | succ j ih =>
    have lt : j<a := by omega
    obtain ⟨r,seen⟩ := ih (by omega)
    simp only [present,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at seen
    have stepOK := atEvery (atEvery checked.1.2 (stage_lt ha lt)) seen.1.1
    have h := ok.2.2.1 j lt
    have edge := at4 stepOK (show H j-k < 4 by omega)
    have leg := legal_real ha ht lt hole early crop
    simp only [jump,seen.1.2,seen.2,leg,↓reduceIte,Bool.and_eq_true] at edge
    rw [eval]
    rcases next_real (i:=i) ha lt with eq|⟨e,eq⟩
    · rw [eq]
      exact ⟨_,present_next edge.1 (stage_next ha lt)⟩
    · have h := edge.2
      rw [ite_eq_left e] at h
      rw [eq]
      exact ⟨_,present_next h (stage_next ha lt)⟩

theorem excludes (ha : Fits F a) (ht : t ≤ F.head)
    (hole : k=1 → i+F.c≤a) (early : k=b → i<t)
    (ok : Good F a k H) (crop : Cropped F a k i b t H)
    (checked : check F k b t B D = true) :
    eval (dfa F B a) k H a 1 ≠ 1 := by
  obtain ⟨r,h⟩ := follows ha ht hole early ok crop checked (Nat.le_refl a)
  rw [stage_end ha] at h
  simp only [present,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have last := atEvery ((Bool.and_eq_true _ _).mp checked).2 h.1.1
  intro e
  simp only [h.1.2,e,bne_self_eq_false] at last
  contradiction

#print axioms excludes

end Interval.Rotor.Scan
