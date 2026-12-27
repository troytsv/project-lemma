import TinyEightLowVAudit
namespace Interval.Eight.Rock.V
open Cube
noncomputable section
variable {a g t u n v i j k m x y z r e f b d p h l : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000


theorem lowbits (h : ∀ i,i<j → x.testBit i) : x%2^j=2^j-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases b:i<j
  · simp [Nat.testBit_mod_two_pow,b,h i b]
  simp [Nat.testBit_mod_two_pow,b]

theorem highbits (h : ∀ i,j≤i → ¬x.testBit i) : x<2^j := by
  by_cases e:x=0
  · rw [e];exact Nat.two_pow_pos j
  exact (Nat.log2_lt e).mp (Nat.lt_of_not_le fun v=>h _ v (Nat.testBit_log2 e))

theorem below (h:x<2^j) (w:j≤i) : ¬x.testBit i := by
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) w))]
  decide

theorem vacant (h : ∀ i,i<j → ¬x.testBit i) : x%2^j=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases b:i<j
  · simp [Nat.testBit_mod_two_pow,b,h i b]
  simp [Nat.testBit_mod_two_pow,b]

theorem rightHole (h:x<2^j-1) :
    let d:=(2^j-1-x).log2
    d<j ∧ ¬x.testBit d ∧ ∀ k,d<k→k<j→x.testBit k := by
  let z:=2^j-1-x
  have p:z≠0:=by unfold z;omega
  have t:=Nat.testBit_log2 p
  have b:=Nat.testBit_two_pow_sub_succ (by omega:x<2^j)
  have c (k):z.testBit k=(decide (k<j) && !x.testBit k):=by
    rw [show z=2^j-(x+1) by unfold z;omega,b k]
  rw [c,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at t
  refine ⟨t.1,by simp only [show 2^j-1-x=z from rfl,t.2];decide,?_⟩
  intro k l u
  have q:=below (x:=z) Nat.lt_log2_self l
  rw [c] at q
  simpa [u] using q

structure Sheet (a : Nat) (P:Board) (t h u n v:Nat) : Prop where
  front : Front a 8 allPts 0 P
  cap : ∀ z,P z → z<a+6 ∨ 2*a-7≤z ∧ z<2*a+5
  hole : ∃ i,i≤6 ∧ ¬P i
  et : t=Jet.digits P 0 12
  eh : h=Jet.digits P (a-7) 7
  eu : u=Jet.digits P a 6
  en : n=Jet.digits P (2*a-7) 7
  ev : v=Jet.digits P (2*a) 5

namespace Sheet
variable (s:Sheet a P t h u n v)
include s

theorem rt (l:j<12): (t.testBit j ↔ P j) := by rw [s.et,Jet.digBit _ _ l,Nat.zero_add]
theorem ru (l:j<6): (u.testBit j ↔ P (a+j)) := by rw [s.eu,Jet.digBit _ _ l]
theorem rn (l:j<7): (n.testBit j ↔ P (2*a-7+j)) := by rw [s.en,Jet.digBit _ _ l]
theorem rv (l:j<5): (v.testBit j ↔ P (2*a+j)) := by rw [s.ev,Jet.digBit _ _ l]
theorem wt : t<4096 := by rw [s.et];exact Jet.width .. 
theorem wu : u<64 := by rw [s.eu];exact Jet.width ..
theorem wn : n<128 := by rw [s.en];exact Jet.width ..
theorem wv : v<32 := by rw [s.ev];exact Jet.width ..

theorem gap : t%128<127 := by
  obtain ⟨i,r,no⟩:=s.hole
  have b:¬(t%2^7).testBit i:=by
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,s.rt (by omega)]
    exact fun w=>no w.2
  apply Nat.lt_of_not_le
  intro e
  have q:t%2^7=2^7-1:=by omega
  rw [q,Nat.testBit_two_pow_sub_one] at b
  simp [show i<7 by omega] at b

theorem last : (127-t%128).log2≤6 ∧ ¬P (127-t%128).log2 ∧
    ∀ j,(127-t%128).log2<j→j≤6→P j := by
  obtain ⟨r,b,f⟩:=rightHole (x:=t%2^7) (j:=7) s.gap
  refine ⟨Nat.le_of_lt_succ r,?_,?_⟩
  · intro p
    apply b
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨r,(s.rt (by omega)).mpr p⟩
  intro j l u
  have w:=f j l (by omega)
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at w
  exact (s.rt (by omega)).mp w.2

theorem tail (live:0<v) : v.log2<5 ∧ P (2*a+v.log2) := by
  have r:=(Nat.log2_lt (by omega:v≠0)).mpr (show v<2^5 from s.wv)
  exact ⟨r,(s.rv r).mp (Nat.testBit_log2 (by omega))⟩

theorem full (_lo:31≤a) (live:0<v) (l:12≤x) (r:x<a) : P x := by
  obtain ⟨b,q⟩:=s.tail live
  exact s.front.2.2 _ q _ trivial (by unfold D;omega)

theorem allHigh (lo:31≤a) (live:0<v) : h=127 := by
  rw [s.eh,Jet.digFull (fun i l=>s.full lo live (by omega) (by omega))]

end Sheet

end
end Interval.Eight.Rock.V

