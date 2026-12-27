import TinyEightShelf
namespace Interval.Eight.Locks
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 95000
variable {a g m n i j k l z x y t u v r e b s : Nat} {P Q:Board}
open Shelf Jet
variable {K N B H d w f q : Nat}

def slot (a g i:Nat):Nat :=
  if i<11 then i else if i<22 then rest a g + (i-11) else rest a g + a-7+(i-22)

def keeper (g:Nat) :=
  if g=3 then 0x7fffffffffbfffffffffdfffffffffeffffffffff7fffffffffbfffffffffdfffffffffeffffffffff7fffffffffbfffffffffdfffffffffeffffffffff7fffffffffbfffffffffdfffffffffeffffffffff7fffffffffbfffff7fffdfffff3fffefffff1ffff7ffff0ffffbffff07fffdffff03fffeffff01ffff7fff00ffffbfff007fffdfff003fffefff001ffff7ff7f001ffbff3f800ffdff1fc007feff0fe003ff7f07f001ffbf03f800ffdf01fc007fef00fe003ff7007f001ffb003f800ffd001fc007fe
  else 0x7fffffffffbfffffffffdfffffffffeffffffffff7fffffffffbfffffffffdfffffffffeffffffffff7fffffffffbfffffffffdfffffffffeffffffffff7fffffffffbfffffffffdfffffffffeffffffffff7fffffffffbfffff7fffdfffff3fffefffff1ffff7ffff0ffffbffff07fffdffff03fffeffff01ffff7fff00ffffbfff007fffdfff003fffefff001ffff7fffe003ffbff7f001ffdff3f800ffeff1fc007ff7f0fe003ffbf07f001ffdf03f800ffef01fc007ff700fe003ffb007f001ffd003f800ffe

def keep (g i:Nat) := (keeper g >>> (40*i))%2^40
def after (g m i:Nat) := m &&& keep g i

def check (g:Nat) := Jet.every (fun i=>Jet.every (fun j=>
  (keep g i).testBit j == (@decide (¬D 31 8 (slot 31 g i) (slot 31 g j)) (by unfold D;infer_instance))) 40) 40

theorem keeps (hg:g=3∨g=4) : check g := by
  rcases hg with rfl|rfl <;> decide +kernel

theorem preserve (lo:31≤a) (hg:g=3∨g=4) (l:i<40) (u:j<40) :
    (keep g i).testBit j ↔ ¬D a 8 (slot a g i) (slot a g j) := by
  have c:=keeps hg;unfold check at c
  have q:=Jet.get c l;have b:=Jet.get q u;rw [beq_iff_eq] at b
  unfold D at b ⊢
  rw [b,decide_eq_true_eq]
  unfold slot rest
  split <;> split <;> repeat' first | omega | split

structure Row (a g:Nat) (P:Board) (m:Nat) : Prop where
  read:∀ i,i<40→(m.testBit i ↔ P (slot a g i))
  all:∀ x,P x → ∃ i,i<40 ∧ x=slot a g i

theorem Row.hit (lo:31≤a) (hg:g=3∨g=4) (b:Row a g P m) (l:i<40) :
    Row a g (cut a 8 P (slot a g i)) (after g m i) := by
  refine ⟨?_,fun x h=>b.all x h.1⟩
  intro j u
  rw [after,Nat.testBit_and,Bool.and_eq_true,b.read _ u,preserve lo hg l u];rfl

def tilt (g:Nat) := 13-2*g

def fire (g m:Nat) := Shelf.scan g (m%2^(g+7)) (m/2^11%2^(2*g+2))
    (2^(tilt g)*(m/2^22)%2^13)

theorem same {n:Nat} (l:m<2^n) (u:∀ j,j<n→(m.testBit j ↔ P (x+j))) :
    digits P x n=m := by
  apply Nat.eq_of_testBit_eq;intro j
  by_cases q:j<n
  · exact Bool.eq_iff_iff.mpr ((digBit _ _ q).trans (u j q).symm)
  have e:=Nat.pow_le_pow_right (n:=2) (by decide) (by omega:n≤j)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width _ _ _) e),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l e)]

theorem Row.test (lo:31≤a) (hg:g=3∨g=4) (b:Row a g P m) :
    Shelf.trigger a g P ↔ fire g m := by
  unfold Shelf.trigger fire
  apply iff_of_eq;congr 2
  · apply same (Nat.mod_lt _ (Nat.two_pow_pos _))
    intro i v;rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true v,
      and_iff_right rfl,b.read _ (by omega),slot,ite_eq_left (by omega),Nat.zero_add]
  · apply same (Nat.mod_lt _ (Nat.two_pow_pos _))
    intro i v;rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true v,
      and_iff_right rfl,Nat.testBit_div_two_pow,b.read _ (by omega),slot,ite_eq_right (by omega),
      ite_eq_left (by omega),show i+11-11=i by omega]
  apply same (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro i v
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true v,and_iff_right rfl,
    ←Nat.add_zero (2^(tilt g)*_),Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos _)]
  unfold tilt
  split
  · rw [Nat.zero_testBit];simp only [Bool.false_eq_true,false_iff]
    intro p;obtain ⟨j,l,e⟩:=b.all _ p;unfold slot rest at e;split at e <;>first |omega|split at e <;>omega
  rw [Nat.testBit_div_two_pow,b.read _ (by omega)]
  have e:slot a g (i-(13-2*g)+22)=2*a+g-17+i:=by unfold slot rest;split <;>first|omega|split <;>omega
  rw [e]
end
end Interval.Eight.Locks
