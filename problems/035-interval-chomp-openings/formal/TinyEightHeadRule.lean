import TinyEightHeadLedger
import TinyEightCubeCheck

namespace Interval.Eight.Cube.Head

theorem stable {e f i j : Nat} (l:e=i ∨ 2≤e ∧ 2≤i ∧ e%2=i%2)
    (r:f%2=j%2) : ledger e f = ledger i j := by
  unfold ledger
  simp only [show (e=0)=(i=0) from propext (by omega),
    show (e=1)=(i=1) from propext (by omega),r,show (e+f)%2=(i+j)%2 by omega]

theorem fixed (e f : Nat) : rule (ledger e f) (triggers e f)=ledger e f := by
  let i := if e<4 then e else 4+e%2
  let j := if f=0 then 0 else 1+(f-1)%2
  have hi : (e<4 ∧ i=e) ∨ (4≤e ∧ i=4+e%2) := by unfold i;split <;> omega
  have hj : (f=0 ∧ j=0) ∨ (1≤f ∧ j=1+(f-1)%2) := by unfold j;split <;> omega
  have r : rule (ledger i j) (triggers i j)=ledger i j :=
    beq_iff_eq.mp (small ⟨i,by omega⟩ ⟨j,by omega⟩)
  have le : e=i ∨ 2≤e ∧ 2≤i ∧ e%2=i%2 := by omega
  have t : triggers e f=triggers i j := by
    unfold triggers
    simp only [stable (e:=e-1) (i:=i-1) (f:=f) (j:=j) (by omega) (by omega),
        stable (f:=f-1) (j:=j-1) le (by omega),
        show (e=0)=(i=0) from propext (by omega),show (f=0)=(j=0) from propext (by omega),
        show f%2=j%2 by omega]
  rwa [t,stable (f:=f) (j:=j) le (by omega)]

def accepts (e f m : Nat) : Prop := (ledger e f).testBit m

theorem unfoldGame {m : Nat} (b:m<2^19) (e f : Nat) :
    accepts e f m ↔
      ¬((e=0 ∧ f%2=0 ∧ high.testBit m) ∨ low.testBit m) ∧
      ¬(0<e ∧ accepts (e-1) f m) ∧ ¬(0<f ∧ accepts e (f-1) m) ∧
      ¬∃ i, i<19 ∧ m.testBit i ∧ accepts e f (child m i) := by
  unfold accepts
  conv => lhs;rw [←fixed e f,rule,inv,Nat.testBit_xor,sky_ok b]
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
#print axioms unfoldGame
end Interval.Eight.Cube.Head

