import EightHeadNextSite
import EightHeadShift
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

open Cube

def bank (a:Nat) (P:Board) : Board := fun i => P (site a i)

theorem countBank (lo:31≤a) (odd:a%2=1) (s:Stage a P)
    (v:View a (slide a allPts P) m) (h:live.testBit m) :
    (pop (bank a P) 0 9+1)%2=pop P 0 a%2 := by
  have head:pop (bank a P) 0 7=pop P 0 7:=by
    apply popEq;intro z l t;rw [bank,site,ite_eq_left t]
  have rest:pop (bank a P) 7 9=pop P (a-2) a:=by
    rw [show pop (bank a P) 7 9=pop (slide (a-9) allPts P) 7 9 from popEq (by
          intro z l t;rw [bank,site,ite_eq_right (by omega),slide,and_iff_right (by trivial:allPts z),
            show a-7+(z-2)=a-9+z by omega]),
      Head.shift,show a-9+7=a-2 by omega,show a-9+9=a by omega]
  obtain ⟨y,l,t,p⟩:=(live_iff lo v).mp h
  have full (x) (i:7≤x) (q:x<a-15):P x:= s.f.2.2 y p x (.inl q) (by unfold D;omega)
  have gap (x) (i:a-15≤x) (q:x<a-8):¬P x:=by intro p;rcases s.f.1 x p with l|l <;> omega
  rw [Rim.popAdd _ (j:=7) (by omega) (by omega),head,rest,
      Rim.popAdd P (j:=7) (l:=0) (r:=a) (by omega) (by omega),
      Rim.popAdd P (j:=a-15) (l:=7) (by omega) (by omega),
      Rim.popAdd P (j:=a-8) (l:=a-15) (by omega) (by omega),
      Rim.popAdd P (j:=a-2) (l:=a-8) (by omega) (by omega),
      popfull full,pop0 gap,popfull s.full]
  omega

theorem debt (lo:31≤a) (odd:a%2=1) (s:Stage a P) (v:View a (slide a allPts P) m)
    (step:Step a P) (h:live.testBit m) (no:¬∃ x, goodAt a 8 (Fedge a) P x) :
    (absence (east a P) (pop P 0 a)).testBit m := by
  rw [absence,Nat.testBit_or,Bool.or_eq_true,neg v.small]
  by_cases b:(ledger (east a P) (pop P 0 a+1)).testBit m
  · left
    have eq (j) (u:j<9) : (act (east a P) j).testBit m ↔ bank a P (0+j):=by
      rw [Nat.zero_add,bank]
      refine ⟨active lo s v u,fun p=>Classical.byContradiction fun r=>?_⟩
      exact no ⟨_,p,(siteHit lo s v step u p).mpr ((inactive v r).mpr b)⟩
    have g:=countBank lo odd s v h
    have w:=flip_eq eq
    have q:=flag_read v.small (pop P 0 a%2==1)
    rw [Nat.testBit_xor]
    cases d:(Cube.flip (act (east a P)) 9).testBit m <;>
      cases k:(flag (pop P 0 a%2==1)).testBit m <;> simp [d,k] at w q ⊢ <;> omega
  exact .inr b

#print axioms debt
end
end Interval.Eight.Next
