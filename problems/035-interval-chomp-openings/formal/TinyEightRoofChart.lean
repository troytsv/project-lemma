import TinyEightRoofWords
namespace Interval.Eight.Roof
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000
variable {a g m n i j k l z x y t r e h s : Nat} {P Q:Board}

def panel (y:Nat) := (2^19-1)-2^(7+y)
def supply (g n:Nat) := 2^(7-g)*n+(2^(7-g)-1)
def bar (y i:Nat) := 2^(y-1)*(i/2^y)
def chart (g y i n w:Nat) :=
  2^19*(2^7*(2^5*(2^6*w + bar y i) + i%2^y) + supply g n)+panel y
def plan (g y i t:Nat) := chart g y i (min (2^g-1) t) (t-(2^g-1))

theorem panelBit (r:y≤5) (j:Nat) :
    (panel y).testBit j ↔ j<19 ∧ j≠7+y := by
  have h:(2^19-1:Nat).testBit (7+y):=by rw [Nat.testBit_two_pow_sub_one];simp;omega
  rw [panel,Cube.erase h,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
theorem barBit (l:1≤y) (i j:Nat) :
    (bar y i).testBit j ↔ y≤j+1 ∧ i.testBit (j+1) := by
  rw [bar,←Nat.add_zero (2^(y-1)*_),Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos _)]
  split
  · simp [show ¬y≤j+1 by omega]
  rw [Nat.testBit_div_two_pow,show j-(y-1)+y=j+1 by omega,and_iff_right (by omega)]

namespace Start
variable (b:Start a g y P)
include b
theorem supplyBit (l:j<7) :
    (supply g (fuel a g P)).testBit j ↔ P (2*a-7+j) := by
  have h:=b.mode;have:=b.lo
  have d:2^(7-g)-1<2^(7-g):=by have:=Nat.two_pow_pos (7-g);omega
  rw [supply,Nat.testBit_two_pow_mul_add _ d]
  split
  · rename_i p
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true p]
    exact iff_of_true rfl (b.full _ (by omega))
  rw [fuel,Jet.digBit _ _ (by omega),show 2*a-g+(j-(7-g))=2*a-7+j by omega]

theorem start :
    Row a (cut a 8 P (a+y)) (plan g y (window a y P) (tick a g y P)) := by
  let i:=window a y P
  let w:=wet a y P
  let n:=fuel a g P
  have u:=b.range;have q:=b.mode;have l:=b.lo
  have si:i<128:=b.windowLt
  have sw:w<2^y:=Jet.width _ _ _
  have sn:n<2^g:=Jet.width _ _ _
  have r1:bar y i<2^6:=by unfold bar;rcases u with u|u|u <;>rw [u] <;>omega
  have r2:i%2^y<2^5:=by
    have t:=Nat.mod_lt i (Nat.two_pow_pos y)
    exact Nat.lt_of_lt_of_le t (Nat.pow_le_pow_right (by decide) (by omega))
  have r3:supply g n<2^7:=by unfold supply;rcases q with q|q <;>subst g <;>omega
  have r4:panel y<2^19:=by unfold panel;have:=Nat.two_pow_pos (7+y);omega
  rw [plan,b.count.1,b.count.2]
  refine ⟨⟨b.front.cutAt (by omega),?_,?_,?_,?_⟩,?_⟩
  · rintro z ⟨_,h⟩;unfold D at h;omega
  · intro z t;exact ⟨b.full _ (by omega),by unfold D;omega⟩
  · have r5:w<2^5:=Nat.lt_of_lt_of_le sw (Nat.pow_le_pow_right (by decide) (by omega))
    change chart g y i n w<2^42
    unfold chart;omega
  · intro j h
    change (chart g y i n w).testBit j ↔ _
    rw [chart,Nat.testBit_two_pow_mul_add _ r4,slot,cut]
    split
    · rw [panelBit (by omega),and_iff_right (by omega),and_iff_right (b.full _ (by omega))]
      unfold D;omega
    rw [Nat.testBit_two_pow_mul_add _ r3]
    split
    · rename_i h'
      rw [b.supplyBit h',ite_eq_left (by omega),and_iff_left (by unfold D;omega)]
    rw [Nat.testBit_two_pow_mul_add _ r2]
    split
    · rename_i hv
      rw [ite_eq_left (by omega),Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,
        b.windowBit (by omega)]
      split
      · rw [show 2*a+(j-19-7)=2*a-7+(j-19) by omega,and_iff_right (by omega),
          and_iff_left (by unfold D;omega)]
      simp only [show ¬j-19-7<y by omega,false_and,false_iff]
      intro p;apply p.2;unfold D;omega
    rw [ite_eq_right (by omega),Nat.testBit_two_pow_mul_add _ r1]
    split
    · rw [barBit (by omega),b.windowBit (by omega)]
      split
      · unfold D;omega
      rw [show 3*a-7+(j-19-7-5+1)=3*a-6+(j-31) by omega,and_comm]
      apply and_congr_right;intro _;unfold D;omega
    have jj:3*a-6+(j-31)=3*a+(j-19-7-5-6):=by omega
    rw [jj]
    by_cases d:j-19-7-5-6<y
    · rw [show w=Jet.digits P (3*a) y from rfl,Jet.digBit _ _ d,and_iff_left (by unfold D;omega)]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le sw (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp only [Bool.false_eq_true,false_iff];intro act;have:=act.2;unfold D at this;omega
  intro z h t
  exact ⟨b.full z (by omega),by unfold D;omega⟩
end Start
end
end Interval.Eight.Roof
