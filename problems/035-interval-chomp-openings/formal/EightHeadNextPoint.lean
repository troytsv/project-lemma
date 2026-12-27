import EightHeadNextRules
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

open Cube

theorem claim_all (e n:Nat) : claim e n=true := by
  let d:=if e=0 then 0 else 1+(e-1)%2
  have q:d<3:=by unfold d;split <;> omega
  have z:(e=0)=(d=0):=propext (by unfold d;split <;> omega)
  have ep:e%2=d%2:=by unfold d;split <;> omega
  have ed:(e-1)%2=(d-1)%2:=by unfold d;split <;> omega
  have f:=fixed ⟨d,q⟩ ⟨n%2,by omega⟩
  change claim d (n%2)=true at f
  have ac:act e=act d:=by
    funext i;unfold act;simp only [Nat.pos_iff_ne_zero,ne_eq,z]
  have ch:change e n=change d (n%2):=by
    funext i;unfold change
    rw [ledger_eq (e':=if i<7 then 0 else d) (n':=n%2+1) (by split <;> omega) (by omega)]
  unfold claim predicted absence changeIf terminal base at f ⊢
  rw [ch,ac,ledger_eq ep (Nat.mod_mod n 2).symm,ledger_eq ep (show (n+1)%2=(n%2+1)%2 by omega),
    ledger_eq ed (Nat.mod_mod n 2).symm,ep]
  simp only [z]
  simp only [Nat.mod_mod] at f
  exact f

theorem neg (l:m<2^19) (p:Nat) : (inv p).testBit m ↔ ¬p.testBit m := by
  rw [inv,Nat.testBit_xor,sky_ok l]
  cases p.testBit m <;> decide

theorem fixed_read (l:m<2^19) (v:¬invalid.testBit m) (e n:Nat) :
    ((ledger e n).testBit m ↔
     (live.testBit m ∧ (predicted e n).testBit m) ∨
     (¬live.testBit m ∧ (base e n).testBit m)) ∧
    (live.testBit m → (ledger e n).testBit m → ¬(either (change e n) 9).testBit m) := by
  have h:=congrArg (fun x:Nat=>x.testBit m) (beq_iff_eq.mp (claim_all e n))
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,Nat.zero_testBit,(neg l _).mpr v,
    Bool.true_and,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h
  constructor
  · rw [show (ledger e n).testBit m = ((live.testBit m && (predicted e n).testBit m) ||
       ((inv live).testBit m && (base e n).testBit m)) by
       exact (show ∀ b c:Bool, (b ^^ c)=false → b=c by decide) _ _ h.1]
    rw [Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,neg l]
  intro g p d
  have f:=h.2
  simp [g,p,d] at f

theorem flag_read (l:m<2^19) (b:Bool) : (flag b).testBit m ↔ b := by
  cases b <;> simp [flag,sky_ok l]

theorem predicted_read (l:m<2^19) (e n:Nat) :
    (predicted e n).testBit m ↔
      ¬(terminal e n).testBit m ∧
      ¬(∃ j,j<19 ∧ m.testBit j ∧ (ledger e n).testBit (child m j)) ∧
      ¬(0<e ∧ (ledger (e-1) n).testBit m) ∧
      ¬(∃ j,j<9 ∧ (act e j).testBit m ∧ (change e n j).testBit m) ∧
      (absence e n).testBit m := by
  have d : (if e=0 then 0 else ledger (e-1) n).testBit m ↔ 0<e ∧ (ledger (e-1) n).testBit m := by
    cases e <;> simp
  rw [predicted,Nat.testBit_and,Bool.and_eq_true,neg l]
  simp only [Nat.testBit_or,Bool.or_eq_true,exits_ok l (Nat.le_refl _),
    Nat.sub_self,Nat.zero_le,true_and,d,some_eq,changeIf,Nat.testBit_and,Bool.and_eq_true,
    not_or,and_assoc]

theorem changed (l:m<2^19) (i e n:Nat) :
    (change e n i).testBit m ↔
    (ledger (if i<7 then 0 else e) (n+1)).testBit (clear (shape i) m 19) := by
  rw [change,sieve_read _ _ l (Nat.le_refl _)]
#print axioms fixed_read
end
end Interval.Eight.Next
