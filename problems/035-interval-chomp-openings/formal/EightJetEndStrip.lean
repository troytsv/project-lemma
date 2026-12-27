import Layout
import EightJetEndKnock
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {a x y z v i j k n m u r t d w : Nat} {P Q : Board} {K : Nat → Nat}

variable {f:Bool}

def Start (a j d:Nat) (f:Bool) :=
  12≤j ∧ j≤a-12 ∧
  ((d=0 ∧ (f=false ∨ j≤a-14)) ∨ (f=true ∧ j>a-14 ∧ d=j-(a-14)))

structure Strip (a j d:Nat) (Q:Board) : Prop where
  lo:31≤a
  odd:a%2=1
  l:12≤j
  h:j≤a-12
  lim:d≤2 ∧ 12≤j-d
  front:Front a 8 (initial a) 0 Q
  row:∀z,z<a-1→(Q z ↔ initial a z ∧ z≠j-1)
  low:∀z,a-1≤z→z<a-1+j→(Q z ↔ z≠a-1+(j-d))
  high:∀z,2*a-1+(j-7)≤z→z<2*a-1+j→(z<3*a-14 ∨ 0<d)→(Q z ↔ z<2*a-1+(j-d))
  cap:∀z,Q z→z<a-1+j ∨ 2*a-1+(j-7)≤z ∧ z<2*a-1+j

theorem Base.strip (b:Base a P f) (s:Start a j d f) : Strip a j d (cut a 8 P (j-1)) := by
  have lo:=b.lo
  unfold Start at s
  refine ⟨lo,b.odd,s.1,s.2.1,by omega,b.front.cutAt (Nat.zero_le _),?_,?_,?_,?_⟩
  · intro z h;rw [cut,b.body _ (by omega)]
    unfold D initial hole
    cases f <;>simp <;>omega
  · intro z l h;rw [cut,b.body _ (by omega)]
    unfold D initial hole
    cases f <;>simp at * <;>omega
  · intro z l h keep
    by_cases q:z<3*a-14
    · rw [cut,b.body _ q]
      unfold D initial hole
      cases f <;>simp at * <;>omega
    have p:f=true:=by cases f <;>simp at * <;>omega
    exact iff_of_false (fun t=>by have:=b.roof p _ t.1;omega) (by omega)
  rintro z ⟨p,u⟩;unfold D at u;omega

theorem Strip.countLow (b:Strip a j d P) :
    pop P (a-1) (a-1+j) + (if d=0 then 0 else 1)=j := by
  have l:=b.l;have h:=b.h;have r:=b.lim;have lo:=b.lo
  split
  · rw [popfull (fun z t u=>(b.low z t u).mpr (by omega))];omega
  have q:=popDrop (P:=allPts) (Q:=P) (show a-1≤a-1+(j-d) by omega)
    (show a-1+(j-d)<a-1+j by omega) trivial (by
      intro z t u;rw [b.low _ t u];exact (and_iff_right trivial).symm)
  unfold allPts at q;rw [popfull (fun _ _ _=>trivial)] at q;omega

theorem Strip.countHigh (b:Strip a j d P) (q:j≤a-13 ∨ 0<d) :
    pop P (2*a-1+(j-7)) (2*a-1+j)=7-d := by
  have l:=b.l;have h:=b.h;have r:=b.lim;have lo:=b.lo
  rw [Rim.popAdd _ (by omega:2*a-1+(j-7)≤2*a-1+(j-d)) (by omega),
    popfull (fun z l u=>(b.high z l (by omega) (by omega)).mpr u),
    pop0 (fun z l u t=>by have:=(b.high z (by omega) u (by omega)).mp t;omega)]
  omega

end
end Interval.Eight.Jet.End
