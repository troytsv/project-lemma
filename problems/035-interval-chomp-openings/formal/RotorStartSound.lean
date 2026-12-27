import RotorStartScan
namespace Interval.Rotor.Start
open Verify Scan
variable {F:Form} {a k b t i j p q r : Nat}
variable {B D : Matrix} {family : Nat → Matrix}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

def word (F:Form) (a k i j:Nat) := k+cap F a i j

theorem follows (ha:Fits F a) (hole:k=1→i+F.c≤a) (late:k=F.last→i+F.delay≤a)
    (test:check F k B D=true) (hj:j≤a) :
    ∃ r, seen F D (stage F a j) r (eval (dfa F B a) k (word F a k i) j 1)
      (pos F i j) (flag F a k i j)=true := by
  simp only [check,Bool.and_eq_true] at test
  induction j with
  | zero =>
    rw [stage_zero ha]
    have b:pos F i 0<F.c+1:=by unfold pos;split <;> omega
    have f:flag F a k i 0=0:=by unfold flag;split <;> omega
    rw [f];exact ⟨_,atEvery test.1.1 b⟩
  | succ j ih =>
    have lt:j<a:=by omega
    obtain ⟨r,v⟩:=ih (by omega)
    simp only [seen,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
    have branch:=atEvery (atEvery test.1.2 (stage_lt ha lt)) v.1.1.1
    have legal:=eligible_real ha lt hole late
    simp only [advance,v.1.1.2,v.1.2,v.2,legal,↓reduceIte,Bool.and_eq_true,limit_real ha lt] at branch
    have diff:word F a k i j-k=cap F a i j:=by unfold word;omega
    rw [eval,diff,flags ha lt]
    rcases next_real (i:=i) ha lt with eq|⟨e,eq⟩
    · rw [eq];exact ⟨_,seen_next branch.1 (stage_next ha lt)⟩
    have other:=branch.2
    rw [ite_eq_left e] at other
    rw [eq];exact ⟨_,seen_next other (stage_next ha lt)⟩

theorem accepted (ha:Fits F a) (hi:i<a) (hole:k=1→i+F.c≤a) (late:k=F.last→i+F.delay≤a)
    (test:check F k B D=true) :
    eval (dfa F B a) k (word F a k i) a 1=1 ↔ k+2=F.last ∧ i+F.delay=a+1 := by
  obtain ⟨r,h⟩:=follows ha hole late test (Nat.le_refl a)
  rw [stage_end ha] at h
  simp only [seen,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have last:=atEvery ((Bool.and_eq_true _ _).mp test).2 h.1.1.1
  have gone:¬pos F i a≤F.c:=by unfold pos;split <;> omega
  simp only [ends,h.1.1.2,h.1.2,h.2,Bool.or_eq_true,decide_eq_true_eq,gone,false_or,
    beq_iff_eq] at last
  rw [Bool.eq_iff_iff] at last
  simp only [beq_iff_eq] at last
  rw [last];unfold flag;split <;> omega

#print axioms accepted
end Interval.Rotor.Start
