import FinalShelfPair
import FinalShelfOdd
import FinalShelfZero
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


theorem Active.allQ (s : Bounds a c k m) (u : Active a c k m j P)
    (p : P (3*a+i)) (range : (1≤i ∧ i≤m) ∨ (k<i ∧ i≤k+m)) :
    Clear a c k P (3*a+i) := by
  have :=s.l;have :=u.lead.low
  by_cases d : j=i
  · subst i
    have := u.before s
    have t : pop (fun z => P (3*a+z)) (j+1) (m+1) ≠ 0 :=
      fun h => Rim.popVoid h (by omega : j+1≤m) (by omega) (u.tail m (by omega) (by omega))
    obtain ⟨z,b,r,g,w⟩ := popMin t
    have first (y) (l : 1≤y) (u' : y<z) (q : P (3*a+y)) : y=j := by
      by_cases e : y<j
      · exact (u.lead.first _ l e q).elim
      by_cases d : j<y
      · exact (w _ (by omega) u' q).elim
      omega
    by_cases a' : z%2=0
    · exact evenCut s u.toBase p range (by omega) (by omega) a' g (by omega) first
    exact oddCut s u (by omega) (by omega) (by omega) g first
  exact evenCut s u.toBase p range u.lead.low u.bound u.lead.even u.lead.mem d
    (fun z l r q => (u.lead.first z l r q).elim)

theorem Active.clearAll (s : Bounds a c k m) (u : Active a c k m j P) (v : Alt a c m P Q)
    (p : P x) (f : ∃ z, 4*a+k+1≤z ∧ z<5*a ∧ ¬D a c x z) :
    Clear a c k P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=u.cap _ p
  obtain ⟨z,l,r,d⟩:=f
  unfold D at d
  by_cases b : x<3*a-2
  · exact generator s u.toBase (by omega) b
  by_cases e : x=3*a-2
  · subst x;exact pairCut s u v
  by_cases e : x=3*a-1
  · exact ((u.row _ (by omega) (by omega)).mp p e).elim
  by_cases e : x=3*a
  · subst x;exact zeroCut s u
  have y : x=3*a+(x-3*a) := by omega
  rw [y] at p ⊢
  apply u.allQ s p
  omega

#print axioms Active.clearAll

end UpperShelf
end
end Screen.DuoPass.FifthHigh
