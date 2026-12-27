import EightHeadFrostRoof
namespace Interval.Eight.Frost
open Cube
open Rim hiding mark
noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000

open Regular

theorem result (lo:31≤a) (hg:g=3∨g=4) (v:View a P m) (roof:Roof a P)
    (count:3≤pop P 6 (a-16)) (e:pop P 6 (a-7)%2=d):
    Loss a 8 (mark a g) P ↔ (last g d).testBit m := by
  rcases hg with rfl|rfl
  · rw [mark,ite_eq_left rfl,Cube.Head.terminal lo roof v]
    rw [Rim.popAdd P (show 6≤a-15 by omega) (show a-15≤a-7 by omega)] at e
    have :=monoPop (l:=6) P (show a-16≤a-15 by omega)
    unfold Cube.Head.accepts Cube.Head.ledger west east
    rw [ite_eq_right (by omega),ite_eq_right (by omega),e,last,ite_eq_left rfl]
  rw [mark,ite_eq_right (by decide),Cube.Next.terminal lo roof v]
  rw [Rim.popAdd P (show 6≤a-16 by omega) (show a-16≤a-7 by omega)] at e
  unfold Cube.Next.accepts Cube.Next.ledger
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),e,last,ite_eq_right (by decide:¬4=3)]

theorem sample (hg:g=3∨g=4) (hy:y=2∨y=4) (m:Nat) :
    let q:=m%2^11
    let z:=pack y q
    ((early g).testBit z=(spark g y).testBit q) ∧
    ((last g 0).testBit z=(zero g y).testBit q) ∧
    ((last g 1).testBit z=(one g y).testBit q) ∧
    ((either (fun i=>lift 19 (6+i) (last g 0)) (y+1)).testBit z=(pick0 g y).testBit q) ∧
    ((either (fun i=>lift 19 (6+i) (last g 1)) (y+1)).testBit z=(pick1 g y).testBit q) := by
  have d:=read hg hy (Nat.mod_lt m (Nat.two_pow_pos 11))
  simp only [probe,Bool.and_eq_true,beq_iff_eq,and_assoc] at d
  exact d

variable (lo:31≤a) (hg:g=3∨g=4) (hy:y=2∨y=4) (f:Fibre a y P m w)
include lo hg hy f
theorem spark_ok :
    (copy (spark g y) (1+y)).testBit m ↔ mark a g P := by
  rw [copy_ok f.ms (small hg hy).1,←(sample hg hy m).1]
  have t:=many lo hy f
  have r:=viewPack lo hy f
  rcases hg with rfl|rfl
  · have b:=monoPop (l:=6) P (by omega:a-16≤a-15)
    rw [mark,ite_eq_left rfl,←Cube.Head.mark_ok lo r,or_iff_right
      (by rintro ⟨q,_⟩; unfold west at q;omega),early,ite_eq_left rfl]
  rw [mark,ite_eq_right (by decide),Interval.Eight.Next.gTrig_read r,
    or_iff_left (by rintro ⟨q,_⟩;omega),early,ite_eq_right (by decide)]

theorem finish_ok (o:a%2=1) (h:w=0):
    Loss a 8 (mark a g) P ↔ (finish g y).testBit m := by
  obtain ⟨_,q,t,_⟩:=sample hg hy m
  obtain ⟨_,b,c,_⟩:=small hg hy
  rw [finish,choose_ok f.ms b c]
  have k:=odd_ok lo hy f o
  simp only [k]
  split
  · rw [←t];exact result lo hg (viewPack lo hy f) (finalRoof hy f h) (Nat.le_trans (by decide) (many lo hy f)) (by assumption)
  rw [←q]
  exact result lo hg (viewPack lo hy f) (finalRoof hy f h) (Nat.le_trans (by decide) (many lo hy f)) (by omega)
end
end Interval.Eight.Frost
