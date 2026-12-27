import FanFifthBSpin
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends

namespace Spin
variable {z d n : Nat} {b : Bool}
def flag (v j : Nat) := decide (0<v ∧ v≤j)

theorem read (r : 2≤z) (vz : z=3 ∨ z%2=0) (vd : d≤3 ∨ (4<d ∧ d%2=0))
    (word : ∀ j, 1≤j → j≤5+2*n → joint a k P j =
      piece (decide (j≠1 ∧ j≠z)) (decide (j≠4 ∧ j≠d)))
    (u : track b (flag z (5+2*n)) (flag d (5+2*n)) i) :
    CrestRead.inside (joint a k P) ⟨true,true,b⟩ (n+1) i=1 := by
  induction n generalizing i with
  | zero =>
    let z' : Fin 5 := ⟨if z≤5 then z else 0,by split <;> omega⟩
    let d' : Fin 5 := ⟨if d≤5 then d else 0,by split <;> omega⟩
    have zr : z'.val≠1 := by unfold z';simp;split <;> omega
    have dr : d'.val<4 := by unfold d';simp;split <;> omega
    have fq : flag z 5=decide (0<z'.val) := by
      unfold flag z';apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];split <;> omega
    have fd : flag d 5=decide (0<d'.val) := by
      unfold flag d';apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];split <;> omega
    have q (j) (l : 1≤j) (v : j≤4) : decide (j≠1 ∧ j≠z)=(if j=1 then false else decide (j≠z'.val)) := by
      unfold z';apply Bool.eq_iff_iff.mpr;split <;> simp only [decide_eq_true_eq,Bool.false_eq_true] <;> first | (split <;> omega) | simp_all only [ne_eq,not_true_eq_false,false_and]
    have h (j) (l : 1≤j) (v : j≤3) : decide (j≠4 ∧ j≠d)=decide (j≠d'.val) := by
      unfold d';apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];split <;> omega
    have j5 : joint a k P 5=solid := by
      rw [word _ (by omega) (by omega),decide_eq_true (by omega : 5≠1 ∧ 5≠z),
          decide_eq_true (by omega : 5≠4 ∧ 5≠d)];rfl
    rw [CrestRead.inside,CrestRead.inside,j5,word 4 (by omega) (by omega),
       word 3 (by omega) (by omega),word 2 (by omega) (by omega),word 1 (by omega) (by omega),
       q 4 (by omega) (by omega),q 3 (by omega) (by omega),q 2 (by omega) (by omega),q 1 (by omega) (by omega),
       h 3 (by omega) (by omega),h 2 (by omega) (by omega),h 1 (by omega) (by omega),
       decide_eq_false (by omega : ¬(4≠4 ∧ 4≠d))]
    change track b (flag z 5) (flag d 5) i at u
    rw [fq,fd] at u
    rcases u with rfl|rfl
    · exact done b false z' d' zr dr
    · exact done b true z' d' zr dr
  | succ n ih =>
    let j:=5+2*n
    have rj : j%2=1 := by unfold j;omega
    have lj : 5≤j := by unfold j;omega
    have uj : j+2=5+2*(n+1) := by unfold j;omega
    have j2 : joint a k P (j+2)=solid := by
      rw [word _ (by omega) (by omega),decide_eq_true (by omega : j+2≠1 ∧ j+2≠z),
          decide_eq_true (by omega : j+2≠4 ∧ j+2≠d)];rfl
    have j1 : joint a k P (j+1)=piece (decide (j+1≠z)) (decide (j+1≠d)) := by
      simp only [word _ (by omega : 1≤j+1) (by omega), and_iff_right (by omega : j+1≠1), and_iff_right (by omega : j+1≠4)]
    have step (v) (e:v≤3 ∨ v%2=0) : flag v (5+2*(n+1))=(flag v j || !decide (j+1≠v)) := by
      apply Bool.eq_iff_iff.mpr;simp [flag];omega
    rw [step z (by omega),step d (by omega)] at u
    rw [CrestRead.inside,show 3+2*(n+1)=j by unfold j;omega,j2,j1]
    apply ih (fun t l h=>word t l (by omega))
    have zf : flag z j=true → decide (j+1≠z)=true := by simp [flag];omega
    have df : flag d j=true → decide (j+1≠d)=true := by simp [flag];omega
    rcases u with rfl|rfl
    · exact swing b _ _ false _ _ zf df
    · exact swing b _ _ true _ _ zf df
end Spin
end Ends
end
end Screen.DuoPass.FanFifth
