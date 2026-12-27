import EightHeadNextStage
import EightHeadNextNest
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

open Cube

def Step (a:Nat) (P:Board) : Prop :=
  ∀ x,P x → ∀ {q:Nat},Stage a (cut a 8 P x) → View a (slide a allPts (cut a 8 P x)) q →
    (Loss a 8 (Fedge a) (cut a 8 P x) ↔ (ledger (east a (cut a 8 P x))
      (pop (cut a 8 P x) 0 a)).testBit q)

theorem static (lo:31≤a) (s:Stage a P) (v:View a (slide a allPts P) m)
    (h:¬live.testBit m) :
    Loss a 8 (Fedge a) P ↔ (base (east a P) (pop P 0 a)).testBit m := by
  have none (z) (l:a+(a-7)≤z) (t:z<2*a):¬ P z:= fun q=>h ((live_iff lo v).mpr ⟨z,l,t,q⟩)
  have cap:Shelf a P:=by
    intro z p
    by_cases r:z<a+(a-7)
    · exact .inl r
    exact .inr ⟨by by_cases t:z<2*a;exact False.elim (none z (by omega) t p);omega,s.cap _ p⟩
  have add:pop P a (2*a)=pop P a (a+6)+east a P:=by
    unfold east
    rw [Rim.popAdd _ (j:=a+6) (by omega) (by omega),
      Rim.popAdd _ (l:=a+6) (j:=a+(a-16)) (by omega) (by omega),
      Rim.popAdd _ (l:=a+(a-16)) (j:=a+(a-7)) (by omega) (by omega),pop0 s.gap,pop0 none]
    omega
  rw [shelf lo s.f cap,and_iff_right (Stage.quiet lo s),add,base,
    Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,
    flag_read v.small,beq_iff_eq,neg v.small,near_odd v,neg v.small,flip_eq (n:=6) (upper_iff lo v)]
  omega
end
end Interval.Eight.Next
