import TinyEightNextLedger
import TinyEightSolve

namespace Interval.Eight.Cube.Next

theorem stable {e f i j : Nat} (l:e=i ∨ 3≤e ∧ 3≤i ∧ e%2=i%2)
    (r:f%2=j%2) : ledger e f = ledger i j := by
  unfold ledger
  simp only [show (e=0)=(i=0) from propext (by omega),
    show (e=1)=(i=1) from propext (by omega),show (e=2)=(i=2) from propext (by omega),r,show (e+f)%2=(i+j)%2 by omega]

theorem fixed (e f : Nat) : rule (ledger e f) (triggers e f)=ledger e f := by
  let i := if e<4 then e else 4+e%2
  let j := if f=0 then 0 else 1+(f-1)%2
  have hi : (e<4 ∧ i=e) ∨ (4≤e ∧ i=4+e%2) := by unfold i;split <;> omega
  have hj : (f=0 ∧ j=0) ∨ (1≤f ∧ j=1+(f-1)%2) := by unfold j;split <;> omega
  have r : rule (ledger i j) (triggers i j)=ledger i j :=
    beq_iff_eq.mp (small ⟨i,by omega⟩ ⟨j,by omega⟩)
  have le : e=i ∨ 3≤e ∧ 3≤i ∧ e%2=i%2 := by omega
  have t : triggers e f=triggers i j := by
    have eq : Interval.Eight.Next.highGate f=Interval.Eight.Next.highGate j := by
      rw [Interval.Eight.Next.highGate_eq f, Interval.Eight.Next.highGate_eq j,show f%2=j%2 by omega]
    unfold triggers
    simp only [eq,stable (e:=e-1) (i:=i-1) (f:=f) (j:=j) (by omega) (by omega),
        stable (f:=f-1) (j:=j-1) le (by omega),
        show (e=0)=(i=0) from propext (by omega),show (f=0)=(j=0) from propext (by omega)]
  rwa [t,stable (f:=f) (j:=j) le (by omega)]

def accepts (e f m : Nat) : Prop := (ledger e f).testBit m

theorem unfoldGame {m : Nat} (b:m<2^19) (e f : Nat) :
    accepts e f m ↔
      ¬(Interval.Eight.Next.lowGate.testBit m ∨ e=0 ∧ (Interval.Eight.Next.highGate f).testBit m) ∧
      ¬(0<e ∧ accepts (e-1) f m) ∧ ¬(0<f ∧ accepts e (f-1) m) ∧
      ¬∃ i, i<19 ∧ m.testBit i ∧ accepts e f (child m i) := by
  unfold accepts
  conv => lhs;rw [←fixed e f,rule,Head.inv,Nat.testBit_xor,sky_ok b]
  rw [Bool.true_xor,Bool.not_eq_true',←Bool.not_eq_true]
  simp only [triggers,Nat.testBit_or,Bool.or_eq_true,exits_ok b (Nat.le_refl _),
    Nat.sub_self,Nat.zero_le,true_and]
  have l : ∀ (p : Prop) [Decidable p] (x : Nat),
      ((if p then x else 0).testBit m ↔ p ∧ x.testBit m) := by
    intro p d x;split <;> simp_all
  have r : ∀ v x : Nat, ((if v=0 then 0 else x).testBit m ↔ 0<v ∧ x.testBit m) := by
    intro v x;cases v <;> simp
  rw [r,r,l]
  grind only

theorem terminal {a m : Nat} {P : Board} (lo:31≤a) (cap:Roof a P) (v:View a P m) :
    Loss a 8 (Interval.Eight.Next.gTrig a) P ↔ accepts (pop P 6 (a-16)) (pop P (a-16) (a-7)) m := by
  refine solve lo (w:=a-16) (by omega) (by omega) accepts ?_ cap v
  intro Q n view
  rw [Interval.Eight.Next.gTrig_read view]
  exact unfoldGame view.small _ _

abbrev good (d m : Nat) : Prop :=
  (if d=0 then p5 else p4).testBit m = true

theorem read {a m d : Nat} {P : Board} (lo:31≤a) (roof:Roof a P) (many:3≤pop P 6 (a-16))
    (eq:pop P 6 (a-7)%2=d) (s:m<2^19)
    (bits:∀ i,i<19→(m.testBit i ↔ P (cell a i))) (ok:good d m) :
    Loss a 8 (Interval.Eight.Next.gTrig a) P := by
  apply (terminal lo roof ⟨s,bits⟩).mpr
  rw [Rim.popAdd P (show 6≤a-16 by omega) (show a-16≤a-7 by omega)] at eq
  unfold accepts ledger
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),eq]
  exact ok

#print axioms terminal
end Interval.Eight.Cube.Next

