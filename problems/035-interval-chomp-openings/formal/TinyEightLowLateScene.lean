import TinyEightLowLateAudit
import EightQuietVDigits
namespace Interval.Eight.Sunset
open Cube
noncomputable section
variable {a g y b i j k t m n z x u w p q r l c:Nat} {P Q:Board}
set_option maxRecDepth 130000
set_option maxHeartbeats 2400000

def point (a y i:Nat) := if i<12 then 2*a-5+i else if i=12 then 2*a+(y-1) else 3*a+(y-7)+(i-13)

structure Shape (a g b y:Nat) (P:Board) : Prop where
  lo : 31≤a
  odd : a%2=1
  cases : Cases g b
  edge : y+b=a
  front : Front a 8 allPts 0 P
  floor : ∀ z,z<2*a-(2*g-3)→(P z ↔ z≠a+y)
  middle : ∀ i,7≤i→i<y-1→P (2*a+i)
  last : y<a-(2*g-3)-1 → P (2*a+(y-1))
  cap : ∀ z,P z → z<2*a+y ∨ 3*a+(y-7)≤z ∧ z<3*a+y

structure Scene (a g b y:Nat) (P:Board) (z:Nat) : Prop extends Shape a g b y P where
  small : z<2^20
  read : ∀ i,i<20→(z.testBit i ↔ P (point a y i))

theorem readWord (P:Board) (a y:Nat) :
    word a y P<2^20 ∧ ∀ i,i<20→((word a y P).testBit i ↔ P (point a y i)) := by
  have h:=Jet.width P (2*a-5) 12
  have q:=digit P (2*a+(y-1))
  have t:bit P (2*a+(y-1))<2^1:=by omega
  have v:=Rock.concat h t
  refine ⟨Rock.concat v (Jet.width P (3*a+(y-7)) 7),?_⟩
  intro i u
  rw [word,Nat.add_comm,Nat.testBit_two_pow_mul_add _ v,point]
  by_cases r:i<12+1
  · rw [ite_eq_left r,Nat.add_comm,Nat.testBit_two_pow_mul_add _ h]
    by_cases l:i<12
    · rw [ite_eq_left l,ite_eq_left l,Jet.digBit _ _ l]
    have e:i=12:=by omega
    rw [ite_eq_right l,ite_eq_right l,ite_eq_left e,e]
    rcases q with ⟨w,p⟩|⟨w,p⟩ <;>simp [w,p]
  rw [ite_eq_right r,ite_eq_right (by omega),ite_eq_right (by omega),Jet.digBit _ _ (by omega)]

theorem relation (lo:31≤a) (cg:Cases g b) (edge:y+b=a) (l:i<20) (r:j<20) :
    D a 8 (point a y i) (point a y j) ↔
    (i=0 ∧ b=4 ∧ j=12) ∨ j=i ∨ i<13 ∧ 13≤j ∧ j<20 ∧ hits b i (j-13) := by
  rcases cg with ⟨m,p,t,q⟩
  unfold D point hits
  by_cases e:i<12
  · rw [ite_eq_left e,ite_eq_left e,decide_eq_true_eq]
    split <;> first|omega|split <;>omega
  rw [ite_eq_right e,ite_eq_right e,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  split <;> split <;> first|omega|split <;>omega

namespace Scene
variable (s:Scene a g b y P z)
include s

theorem after (h:i<20) (e:enabled g b i) (p:z.testBit i) :
    Scene a g b y (cut a 8 P (point a y i)) (child b i z) := by
  have lo:=s.lo;have edge:=s.edge
  obtain ⟨cg,lb,ub,bb⟩:=s.cases
  have act: (2≤i ∨ g=4) ∧ (i≠12 ∨ b=2*g-2) := by simpa [enabled] using e
  obtain ⟨v,r⟩:=child_ok (b:=b) s.small p
  refine ⟨⟨lo,s.odd,s.cases,edge,s.front.cutAt (Nat.zero_le _),?_,?_,?_,fun x t=>s.cap x t.1⟩,v,?_⟩
  · intro x l
    rw [cut,s.floor _ l]
    apply and_iff_left;unfold D point;split <;> first|omega|split <;>omega
  · intro j l u
    exact ⟨s.middle j l u,by unfold D point;split <;> first|omega|split <;>omega⟩
  · intro r
    exact ⟨s.last r,by unfold D point;split <;> first|omega|split <;>omega⟩
  intro j l
  rw [cut,relation lo s.cases edge h l,r,s.read j l]
  rw [or_iff_right (by omega)]
  simp [not_or]

theorem fixed (h:g=3) : z.testBit 0 ∧ (z.testBit 1 ↔ b≠4) := by
  have edge:=s.edge;have lo:=s.lo
  obtain ⟨_,w,r,p⟩:=s.cases
  rw [s.read _ (by decide),s.read _ (by decide)]
  simp only [point,show 0<12 by decide,show 1<12 by decide,ite_true]
  rw [s.floor _ (by omega),s.floor _ (by omega)]
  omega

theorem held (h:b≠2*g-2) : z.testBit 12 := by
  have edge:=s.edge;have lo:=s.lo
  obtain ⟨_,w,r,p⟩:=s.cases
  exact (s.read _ (by decide:12<20)).mpr (s.last (by omega))

theorem forced : force g b (z%8192) := by
  rw [force,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rcases s.cases.1 with h|h
    · right
      have q:=s.fixed h
      simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at q
      split <;>omega
    exact .inl h
  by_cases e:b=2*g-2
  · exact .inl e
  right
  rw [show 8192=2^13 by decide,Nat.testBit_mod_two_pow,decide_eq_true (by decide:12<13),Bool.true_and]
  exact s.held e

theorem clean : ¬(bad g b).testBit z := by
  have pl (i:Nat) (l:i<20) : (plane i 20).testBit z=z.testBit i := by
    rw [plane_ok _ _ _ l,decide_eq_true s.small,Bool.true_and]
  rw [bad,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true,some_eq]
  rintro ((e|e)|⟨i,l,p⟩)
  · split at e
    · simp at e
    obtain ⟨w,q⟩:=s.fixed (by have:=s.cases.1;omega)
    rw [Nat.testBit_or,Bool.or_eq_true,Tower.inv_ok s.small,pl 0 (by decide),or_iff_right (not_not_intro w)] at e
    split at e
    · rw [pl 1 (by decide)] at e
      exact q.mp e (by assumption)
    rw [Tower.inv_ok s.small,pl 1 (by decide)] at e
    exact e (q.mpr (by assumption))
  · split at e
    · simp at e
    rw [Tower.inv_ok s.small,pl 12 (by decide)] at e
    exact e (s.held (by assumption))
  rw [Nat.testBit_and,Bool.and_eq_true,Tower.inv_ok s.small,pl _ (by omega),some_eq] at p
  obtain ⟨no,j,h,u⟩:=p
  split at u
  · rw [pl _ (by omega),s.read _ (by omega)] at u
    apply no
    rw [s.read _ (by omega)]
    exact s.front.2.2 _ u _ trivial ((relation s.lo s.cases s.edge (by omega) (by omega)).mpr
      (.inr (.inr ⟨l,by omega,by omega,by rw [show 13+j-13=j by omega];assumption⟩)))
  simp at u

theorem chunk (l:i+j≤12) :
    Jet.digits P (2*a-5+i) j=(z%8192/2^i)%2^j := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_div_two_pow,
    show 8192=2^13 by decide,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
  by_cases u:k<j
  · rw [and_iff_right u,and_iff_right (by omega),s.read _ (by omega),point,ite_eq_left (by omega),Jet.digBit _ _ u]
    rw [show 2*a-5+i+k=2*a-5+(k+i) by omega]
  rw [Bool.eq_false_iff.mpr (Rock.V.below (Jet.width ..) (by omega))]
  simp [u]

theorem bit12 : (z%8192).testBit 12 ↔ P (2*a+(y-1)) := by
  rw [show 8192=2^13 by decide,Nat.testBit_mod_two_pow,decide_eq_true (by decide:12<13),Bool.true_and,s.read _ (by decide)]
  rfl
end Scene

end
end Interval.Eight.Sunset

