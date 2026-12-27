import TinyEightLowVRule
namespace Interval.Eight.Rock.V
open Cube
noncomputable section
variable {a g t u n v i j k m x y z r e f b d p h l : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000

theorem terminalSmall (lo:31≤a) (hg:g=3 ∨ g=4) (w:View a P m)
    (cap:Roof a P) (many:2≤pop P 6 (a-16))
    (extra:pop P 6 (a-16)=2 → pop P (a-16) (a-7)=9) (eq:pop P 6 (a-7)%2=d) :
    Loss a 8 (Regular.mark a g) P ↔ (endMask g d).testBit m := by
  rcases hg with rfl|rfl
  · rw [Regular.mark,ite_eq_left rfl,Cube.Head.terminal lo cap w]
    rw [Rim.popAdd P (j:=a-15) (by omega) (by omega)] at eq
    have :=monoPop (l:=6) P (by omega:a-16≤a-15)
    unfold Cube.Head.accepts Cube.Head.ledger west east endMask
    rw [ite_eq_right (by omega),ite_eq_right (by omega),eq,ite_eq_left rfl]
  rw [Regular.mark,ite_eq_right (by decide),Cube.Next.terminal lo cap w]
  rw [Rim.popAdd P (j:=a-16) (by omega) (by omega)] at eq
  unfold Cube.Next.accepts Cube.Next.ledger endMask
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),eq,
    ite_eq_right (by decide:¬4=3)]

namespace Sheet
variable (s:Sheet a P t h u n v) (lo:31≤a) (live:0<v)
include s

theorem view (lo:31≤a) : View a P (raw t h u) := by
  have b:=Nat.mod_lt t (Nat.two_pow_pos 6)
  have c:h<2^7:=by rw [s.eh];exact Jet.width ..
  have d:u<2^6:=s.wu
  have e:=concat b c
  refine ⟨concat e d,?_⟩
  intro j l
  unfold raw
  rw [show 8192=2^(6+7) by decide,Nat.add_comm,Nat.testBit_two_pow_mul_add _ e]
  by_cases hi:j<6+7
  · rw [ite_eq_left hi,Nat.add_comm,Nat.testBit_two_pow_mul_add _ b]
    by_cases w:j<6
    · rw [ite_eq_left w,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,and_iff_right w,
        s.rt (by omega),cell,ite_eq_left w]
    rw [ite_eq_right w,s.eh,Jet.digBit _ _ (by omega),cell,ite_eq_right w,show a-7+(j-6)=a-13+j by omega]
  rw [ite_eq_right hi,s.ru (by omega),cell,ite_eq_right (by omega),show a+(j-(6+7))=a-13+j by omega]

theorem bits (r:j<12) : bit P j=t/2^j%2 := by
  have q:=s.rt r
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at q
  rcases digit P j with ⟨b,f⟩|⟨b,f⟩
  · exact b.trans (q.mpr f).symm
  have :=mt q.mp f
  omega

include lo live
theorem parity (odd:a%2=1) : pop P 6 (a-7)%2=par t := by
  rw [Rim.popAdd P (j:=12) (by omega) (by omega),popfull (fun z l r=>s.full lo live l (by omega))]
  simp only [pop,show 6≤11 by decide,show 6≤10 by decide,show 6≤9 by decide,
    show 6≤8 by decide,show 6≤7 by decide,Nat.le_refl,ite_true,ite_false,show ¬6≤0 by decide,show ¬6≤1 by decide,show ¬6≤2 by decide,show ¬6≤3 by decide,show ¬6≤4 by decide,show ¬6≤5 by decide]
  have e6:=s.bits (by decide:6<12)
  have e7:=s.bits (by decide:7<12)
  have e8:=s.bits (by decide:8<12)
  have e9:=s.bits (by decide:9<12)
  have e10:=s.bits (by decide:10<12)
  have e11:=s.bits (by decide:11<12)
  unfold par
  omega

theorem many : 3≤pop P 6 (a-16) := by
  rw [Rim.popAdd P (j:=12) (by omega) (by omega),popfull (fun z l r=>s.full lo live l (by omega))]
  omega

theorem marked (hg:g=3 ∨ g=4) :
    (early g).testBit (raw t 127 u) ↔ Regular.mark a g P := by
  have w:=s.view lo
  rw [s.allHigh lo live] at w
  have many:=s.many lo live
  rcases hg with rfl|rfl
  · have :=monoPop (l:=6) P (show a-16≤a-15 by omega)
    rw [Regular.mark,ite_eq_left rfl,←Cube.Head.mark_ok lo w,early,ite_eq_left rfl]
    simp [west,show pop P 6 (a-15)≠0 by omega]
  rw [Regular.mark,ite_eq_right (by decide),Interval.Eight.Next.gTrig_read w,early,
    ite_eq_right (by decide)]
  simp [show pop P 6 (a-16)≠0 by omega]

theorem plenty (p:P x) : 2≤pop (cut a 8 P x) 6 (a-16) ∧
    (pop (cut a 8 P x) 6 (a-16)=2 → pop (cut a 8 P x) (a-16) (a-7)=9) := by
  have q:=s.many lo live
  by_cases e:6≤x ∧ x<a-16
  · have :=Rim.dPop (a:=a) (c:=8) (by omega) e.1 e.2 p
    refine ⟨by omega,fun _=>?_⟩
    rw [Rim.cPop (by omega) (by omega),popfull (fun z l r=>s.full lo live (by omega) (by omega))]
    omega
  rw [Rim.cPop (by omega) (by omega)]
  omega

theorem change (odd:a%2=1) (p:P x) :
    pop (cut a 8 P x) 6 (a-7)%2=if 6≤x ∧ x<a-7 then 1-par t else par t := by
  have q:=s.parity lo live odd
  split
  · next e =>
      have :=Rim.dPop (a:=a) (c:=8) (by omega) e.1 e.2 p
      omega
  rw [Rim.cPop (by omega) (by omega),q]
end Sheet

end
end Interval.Eight.Rock.V

