import Frontier
import Strategy

namespace IntervalChomp.Periodic

structure Verdict where
  bits : Nat
  win : Bool
  links : Nat

abbrev Verdicts := Nat → Verdict

def checkChild (cap width : Nat) (cut : Nat → Nat) (rows : Verdicts)
    (i m key : Nat) (win : Bool) : Bool :=
  let j := key % 2^width
  decide (m < cap) && (rows i).bits.testBit m && decide (j < i) &&
    ((rows i).bits &&& cut m == (rows j).bits) && ((rows j).win == win)

def checkRow (cap width moveWidth : Nat) (cut : Nat → Nat) (rows : Verdicts)
    (i : Nat) : Bool :=
  let r := rows i
  if r.win then
    checkChild cap width cut rows i (r.links % 2^moveWidth) (r.links >>> moveWidth) false
  else
    every (fun m => if r.bits.testBit m then
      checkChild cap width cut rows i m (r.links >>> (width*m)) true else true) cap

private theorem child_verified {a k cap width i m key : Nat} {cut : Nat → Nat}
    {rows : Verdicts} {win : Bool}
    (ha : 0 < a) (cuts : validCuts a k cap cut = true)
    (ok : checkChild cap width cut rows i m key win = true) :
    m ∈ view cap (rows i).bits ∧ key % 2^width < i ∧
      view cap (rows (key % 2^width)).bits = move a k (view cap (rows i).bits) m ∧
      (rows (key % 2^width)).win = win := by
  simp only [checkChild, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hm, hb⟩, hj⟩, hbits⟩, hwin⟩ := ok
  exact ⟨⟨hm,hb⟩,hj, hbits ▸ cut_view ha cuts hm,hwin⟩

theorem checked_losing_iff {a k cap width moveWidth limit : Nat} {cut : Nat → Nat}
    {rows : Verdicts} (ha : 0 < a) (cuts : validCuts a k cap cut = true)
    (checked : ∀ i < limit, checkRow cap width moveWidth cut rows i = true) :
    ∀ i < limit, Losing a k (view cap (rows i).bits) ↔ (rows i).win = false := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases hwin : (rows i).win = true
    · have hok : checkChild cap width cut rows i
        ((rows i).links % 2^moveWidth) ((rows i).links >>> moveWidth) false = true := by
          simpa only [checkRow,hwin,ite_true] using checked i hi
      obtain ⟨hm,hj,hb,hw⟩ := child_verified ha cuts hok
      have hchild := (ih _ hj (by omega)).mpr hw
      have hW : Winning a k (view cap (rows i).bits) := ⟨_,hm,hb ▸ hchild⟩
      have hL := (winning_iff_not_losing_bounded (P:=view cap (rows i).bits) (fun _ hy => hy.1)).mp hW
      simp [hwin,hL]
    · have hfalse : (rows i).win = false := Bool.eq_false_iff.mpr hwin
      have hok := checked i hi
      simp only [checkRow,hfalse,Bool.false_eq_true,ite_false] at hok
      suffices h : Losing a k (view cap (rows i).bits) by simp [hfalse,h]
      apply Losing.step
      intro m hm
      have hmok : checkChild cap width cut rows i m ((rows i).links >>> (width*m))
          true = true := by
        simpa only [hm.2,ite_true] using every_spec hok m hm.1
      obtain ⟨_,hj,hb,hw⟩ := child_verified ha cuts hmok
      have hn : ¬ Losing a k (view cap (rows (((rows i).links >>> (width*m)) % 2^width)).bits) := by
        intro h
        exact Bool.noConfusion (hw.symm.trans ((ih _ hj (by omega)).mp h))
      have hW := (winning_iff_not_losing_bounded (P:=view cap (rows (((rows i).links >>> (width*m)) % 2^width)).bits) (fun _ hy => hy.1)).mpr hn
      rw [hb] at hW
      obtain ⟨r,hr,hl⟩ := hW
      exact ReplyExists.choose r hr hl

theorem conductor_of_block {a k g : Nat} (ha : 0 < a)
    (hblock : ∀ d, g < d → d ≤ g+a → Generated a k d) :
    ∀ d, g < d → Generated a k d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    by_cases hb : d ≤ g+a
    · exact hblock d hd hb
    · have hyp : Generated a k (d-a) := ih (d-a) (by omega) (by omega)
      have h := Generated.step (g := a) hyp le_rfl (Nat.le_add_right _ _)
      rwa [Nat.sub_add_cancel (by omega)] at h

end IntervalChomp.Periodic
