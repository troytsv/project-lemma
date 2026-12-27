import TinyEightTowerTest
namespace Interval.Eight.Tower
open Cube
set_option maxHeartbeats 800000
variable {w g s a r i : Nat} {P:Board}

def fall (w i:Nat) := if i<7 then (w-2^i)%2^(13+i) else w-2^i

theorem fall_bit (h:w.testBit i) (j:Nat) :
    (fall w i).testBit j ↔ w.testBit j ∧ j≠i ∧ (7≤i ∨ j<13+i) := by
  unfold fall
  split <;> simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,erase h] <;>
    by_cases e:w.testBit j=true <;> simp [e] <;> omega

theorem leave_ok (v:w<2^20) (h:r≤20) (z:Nat) :
    (leave z r).testBit w ↔ ∃ i, 20-r≤i ∧ i<20 ∧ w.testBit i ∧ z.testBit (fall w i) := by
  induction r with
  | zero =>
    rw [leave,Nat.zero_testBit]
    simp only [Bool.false_eq_true,false_iff,not_exists]
    intro i;omega
  | succ r ih =>
    rw [leave,Nat.testBit_or,Bool.or_eq_true,ih (by omega),lift_ok (by omega) v,Bool.and_eq_true]
    have q : (if r<13 then z else jam 20 z (r-12)).testBit (w-2^(19-r)) =
        z.testBit (fall w (19-r)) := by
      unfold fall
      split
      · rw [ite_eq_right (by omega)]
      rw [ite_eq_left (by omega : 19-r<7),jam_ok (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le ..) v)]
      rw [show 20-(r-12)=13+(19-r) by omega]
    rw [q]
    constructor
    · rintro (⟨i,u,w1,f⟩|b)
      · exact ⟨i,by omega,w1,f⟩
      exact ⟨_,by omega,by omega,b⟩
    rintro ⟨i,u,w1,f⟩
    by_cases b:i=19-r
    · exact Or.inr (b ▸ f)
    exact Or.inl ⟨i,by omega,w1,f⟩

theorem union_ok (f:Nat→Nat) (l:List Nat) (w:Nat) :
    (union f l).testBit w ↔ ∃ i,i∈l ∧ (f i).testBit w := by
  induction l with
  | nil=>simp [union]
  | cons i l ih=>rw [union,Nat.testBit_or,Bool.or_eq_true,ih];simp only [List.mem_cons];grind only

theorem inv_ok (v:w<2^20) (p:Nat) : (inv p).testBit w ↔ ¬p.testBit w := by
  rw [inv,Nat.testBit_xor,sky_ok v]
  cases p.testBit w <;>decide

theorem below_ok (i w:Nat) : (below i).testBit w ↔ w<2^(13+i) := by
  simp [below,Nat.shiftLeft_eq]

theorem Row.active (lo:31≤a) (b:Row a P w) (alive:8192≤w) :
    Tower.active.testBit w = true := by
  rw [Tower.active,inv_ok b.small,Nat.testBit_or,Bool.or_eq_true,below_ok,some_eq]
  rintro (u|⟨i,l,t⟩)
  · omega
  rw [Nat.testBit_and,Bool.and_eq_true,plane_ok _ _ _ (by omega),some_eq] at t
  obtain ⟨hi,j,h,p⟩:=t
  rw [Bool.and_eq_true,b.read _ (by omega),pt,ite_eq_right (by omega),
      show 13+i-13=i by omega] at hi
  rw [inv_ok b.small,plane_ok _ _ _ (by omega),Bool.and_eq_true,b.read _ (by omega),
    pt,ite_eq_left (by omega)] at p
  exact p ⟨decide_eq_true b.small,b.front.2.2 _ hi.2 _ trivial (by unfold D;omega)⟩

theorem band (hg:g=3 ∨ g=4) (hs:s<8) :
    test g s = true := by
  simpa only [show 3+(g-3)=g by omega] using checked ⟨g-3,by omega⟩ ⟨s,hs⟩

theorem denied (hg:g=3 ∨ g=4) (hs:s<8) (h:active.testBit w) (v:w<2^20)
    (p:Nat) (e:p=low g s ∨ p=high g s) :
    (table g s).testBit w ↔ ¬p.testBit w := by
  have t:=band hg hs
  rw [test,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at t
  have eq: active &&& inv p=active &&& table g s := e.elim (fun x=>x.symm ▸ t.1.1) (fun x=>x.symm ▸ t.1.2)
  have u:=congrArg (fun q:Nat=>q.testBit w) eq.symm
  simp only [Nat.testBit_and,h,Bool.true_and] at u
  rw [u,inv_ok v]

theorem flat (hg:g=3 ∨ g=4) (hs:s<8) (b:w<8192) :
    (table g s).testBit w=(chainMask g 0 (toChain s)).testBit w := by
  have t:=band hg hs
  rw [test,Bool.and_eq_true] at t
  rw [←beq_iff_eq.mp t.2,Nat.testBit_and,(below_ok 0 w).mpr b,Bool.and_true]

def termsWin (g s w:Nat) := (plain g).testBit w = true ∨
  ∃ i,i<20 ∧ w.testBit i ∧ (table g s).testBit (fall w i)
theorem base_ok (v:w<2^20) :
    (terms g s).testBit w ↔ termsWin g s w := by
  simp only [terms,Nat.testBit_or,Bool.or_eq_true,leave_ok v (Nat.le_refl _),termsWin,
    Nat.sub_self,Nat.zero_le,true_and]

theorem upper_ok (v:w<2^20) :
    (high g s).testBit w ↔ (termsWin g s w ∨ ∃ q,q∈mayT s ∧ (chainMask g 1 q).testBit (w%8192)) ∨
      ∃ t,t∈mayU s ∧ (table g t).testBit w := by
  rw [high,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true,base_ok v,
    jam_ok (by decide) v,union_ok,union_ok]
theorem lower_ok (v:w<2^20) :
    (low g s).testBit w ↔ (termsWin g s w ∨ ∃ q,q∈mustT s ∧ (chainMask g 1 q).testBit (w%8192)) ∨
      (s≠0 ∧ ∀ t,t∈mustU s → (table g t).testBit w) := by
  rw [low,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true,base_ok v,
    jam_ok (by decide) v,union_ok]
  refine or_congr Iff.rfl ?_
  split
  · simp [*]
  rw [inv_ok v,union_ok]
  simp only [inv_ok v,not_exists,not_and];simp [*]

end Interval.Eight.Tower
