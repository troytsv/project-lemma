import EightHeadNextDebt
import EightHeadNextAbove
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

open Cube

def TerminalLaw (a:Nat) := ∀ {P:Board} {m:Nat},Stage a P → View a (slide a allPts P) m →
  live.testBit m → ((terminal (east a P) (pop P 0 a)).testBit m ↔
    ∃ x,(7≤x ∧ x<a-15 ∨ a-8≤x ∧ x<a-2) ∧ goodAt a 8 (Fedge a) P x)

theorem lawOf (lo:31≤a) (odd:a%2=1) (endgame:TerminalLaw a) : Law a := by
  intro P m s v
  induction e:count P (3*a) using Nat.strongRecOn generalizing P m with
  | ind n ih =>
    have step:Step a P:=by
      intro x p q w u
      exact ih _ (e ▸ dropSize a 8 p (3*a) (by have:=s.cap x p;omega)) w u rfl
    obtain ⟨r,d⟩:=fixed_read v.small (valid lo v s) (east a P) (pop P 0 a)
    by_cases h:live.testBit m
    · have b:=above lo s v step
      have pred:=(r.trans (or_iff_left (fun z=>z.1 h))).trans (and_iff_right h)
      rw [predicted_read v.small,endgame s v h] at pred
      rw [recursion,and_iff_right (Stage.quiet lo s)]
      constructor
      · intro no
        have up:=not_or.mp (mt b.mpr (by rintro ⟨x,_,w⟩;exact no ⟨_,w⟩))
        refine pred.mpr ⟨by rintro ⟨x,_,w⟩;exact no ⟨_,w⟩,up.1,up.2,?_,debt lo odd s v step h no⟩
        rintro ⟨j,t,p,q⟩
        have f:=active lo s v t p
        exact no ⟨_,f,(siteHit lo s v step t f).mpr q⟩
      intro z
      have excl:=d h z
      rw [some_eq] at excl
      have ban (j) (t:j<9) (w:goodAt a 8 (Fedge a) P (site a j)):=excl ⟨j,t,(siteHit lo s v step t w.1).mp w.2⟩
      obtain ⟨q,w,t,_⟩:=pred.mp z
      rintro ⟨x,p,f⟩
      by_cases xa:a≤x
      · exact not_or.mpr ⟨w,t⟩ (b.mp ⟨x,xa,p,f⟩)
      by_cases l:x<7
      · exact ban x (by omega) (by rw [site,ite_eq_left l];exact ⟨p,f⟩)
      by_cases u:a-2≤x
      · exact ban (7+(x-(a-2))) (by omega) (by
          rw [site,ite_eq_right (by omega),show a-7+(7+(x-(a-2))-2)=x by omega];exact ⟨p,f⟩)
      exact q ⟨x,by rcases s.f.1 _ p with b|b <;> omega,p,f⟩
    rw [r,or_iff_right (fun z=>h z.1),and_iff_right h,static lo s v h]

#print axioms lawOf
end
end Interval.Eight.Next
