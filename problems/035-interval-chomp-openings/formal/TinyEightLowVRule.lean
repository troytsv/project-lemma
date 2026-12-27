import TinyEightLowVSheet
namespace Interval.Eight.Rock.V
open Cube
noncomputable section
variable {a g t u n v i j k m x y z r e f b d p h l : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000

theorem separate (l:u<2^d) (p:n%2^d=0) : u|||n=n+u := by
  have e:n=2^d*(n/2^d):=by have :=Nat.mod_add_div n (2^d);omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or,e, Nat.testBit_two_pow_mul_add _ l]
  by_cases lt:j<d
  · have h:=congrArg (fun x:Nat=>x.testBit j) p
    simp only [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and,Nat.zero_testBit] at h
    rw [←e,h,ite_eq_left lt,Bool.or_false]
  rw [ite_eq_right lt,←e,Nat.testBit_div_two_pow,Nat.sub_add_cancel (by omega),Bool.eq_false_iff.mpr (below l (by omega)),Bool.false_or]

def pack (u n v:Nat) := v%2^v.log2 + 2^v.log2*((u|||n)/2^(v.log2+1))

theorem recover (r:v.log2<5) (l:0<v) (c:u|||n<128)
    (u0:(u|||n)%2^(v.log2+1)=2^(v.log2+1)-1) :
    pack u n v<64 ∧ packV v.log2 (pack u n v)=v ∧ packC v.log2 (pack u n v)=u|||n := by
  have h:=Nat.log2_self_le (by omega:v≠0)
  have b:=Nat.lt_log2_self (n:=v)
  unfold pack packV packC
  rcases (by omega : v.log2=0 ∨ v.log2=1 ∨ v.log2=2 ∨ v.log2=3 ∨ v.log2=4) with
    e|e|e|e|e <;> rw [e] at h b u0 ⊢ <;> omega

theorem recoverT (r:v.log2<5) (w:t<4096) (s:4095-t<2^(v.log2+8))
    (t0:t%2^(v.log2+1)=2^(v.log2+1)-1) :
    packT v.log2 (t/2^(v.log2+1)%128)=t := by
  unfold packT
  rcases (by omega : v.log2=0 ∨ v.log2=1 ∨ v.log2=2 ∨ v.log2=3 ∨ v.log2=4) with
    e|e|e|e|e <;> rw [e] at s t0 ⊢ <;> omega

namespace Sheet
variable (s:Sheet a P t h u n v) (lo:31≤a) (live:0<v)
include s lo live
theorem split :
    (u|||n)%2^(4095-t).log2=u ∧ (u|||n)-u=n ∧ valid t u v := by
  have w:=s.wt
  have g:=s.gap
  have wu:=s.wu
  have wn:=s.wn
  have wv:=s.wv
  obtain ⟨r,top⟩:=s.tail live
  obtain ⟨lim,abs,_⟩:=rightHole (x:=t) (j:=12) (by omega)
  let d:=(4095-t).log2
  have low:d<12:=lim
  have miss:¬P d:=mt (s.rt low).mpr abs
  have subN:n%2^d=0:=by
    apply vacant
    intro j l q
    by_cases z:j<7
    · exact miss (s.front.2.2 _ ((s.rn z).mp q) _ trivial (by unfold D;omega))
    exact below (show n<2^7 from wn) (by omega) q
  have subU:u<2^d:=by
    apply highbits
    intro j l q
    by_cases z:j<6
    · exact miss (s.front.2.2 _ ((s.ru z).mp q) _ trivial (by unfold D;omega))
    exact below (show u<2^6 from wu) (by omega) q
  have pr:P (a+0):=s.front.2.2 _ top _ trivial (by unfold D;omega)
  have up:u≠0:=by
    have b:=(s.ru (by decide:0<6)).mpr pr
    intro h;rw [h] at b;contradiction
  have q:=(Nat.log2_lt up).mpr (show u<2^6 from wu)
  have pu:=(s.ru q).mp (Nat.testBit_log2 up)
  rw [separate subU subN]
  refine ⟨?_,by omega,by omega,wu,?_,?_⟩
  · change (n+u)%2^d=u
    rw [Nat.add_mod,subN,Nat.zero_add,Nat.mod_eq_of_lt subU,Nat.mod_eq_of_lt subU]
  · apply lowbits
    intro j l
    exact (s.rt (by omega)).mpr (s.front.2.2 _ pu _ trivial (by unfold D;omega))
  apply vacant
  intro j l b
  by_cases z:j<5
  · exact miss (s.front.2.2 _ ((s.rv z).mp b) _ trivial (by unfold D;omega))
  exact below (show v<2^5 from wv) (by omega) b

theorem rule (hg:g=3 ∨ g=4) :
    accepted g t u n v ↔ ¬win g t u n v := by
  have w:=s.wt
  have wu:=s.wu
  have wn:=s.wn
  obtain ⟨r,top⟩:=s.tail live
  have c:u|||n<2^7:=by
    apply highbits
    intro j l
    rw [Nat.testBit_or,Bool.or_eq_true]
    exact not_or_intro (below (show u<2^6 from wu) (by omega)) (below (show n<2^7 from wn) l)
  obtain ⟨b,vv,cc⟩:=recover r live c (by
    apply lowbits
    intro j l;rw [Nat.testBit_or,Bool.or_eq_true]
    exact .inl ((s.ru (by omega)).mpr (s.front.2.2 _ top _ trivial (by unfold D;omega))))
  have tt:=recoverT r w (by
    apply highbits
    intro j l
    rw [show 4095-t=2^12-(t+1) by omega,Nat.testBit_two_pow_sub_succ w,Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨h,b⟩
    have q:=(s.rt h).mpr (s.front.2.2 _ top _ trivial (by unfold D;omega))
    simp [q] at b) (by
      apply lowbits
      intro j l;exact (s.rt (by omega)).mpr (s.front.2.2 _ top _ trivial (by unfold D;omega)))
  obtain ⟨uu,nn,ok⟩:=s.split lo live
  have e:=audit hg r ⟨t/2^(v.log2+1)%128,by omega⟩ ⟨pack u n v,b⟩
  simp only [check,tt,vv,cc,uu,nn,decide_eq_true ok,Bool.not_true,Bool.false_or,beq_iff_eq] at e
  unfold accepted addr
  change (answer g v.log2).testBit (t/2^(v.log2+1)%128+128*pack u n v) ↔ _
  rw [e]
  simp

end Sheet
#print axioms Sheet.rule

end
end Interval.Eight.Rock.V

