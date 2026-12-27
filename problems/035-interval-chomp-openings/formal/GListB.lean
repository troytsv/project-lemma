import GBWindow
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def selectB (a r d m : Nat) (P : Board) (i : Nat) :=
  d+2≤m+i ∧ i<r ∧ (i%2=1 ∨ d<i) ∧
  (if d=2*m then
    (cs a P (min i d) i + ds a P (i-m) (min i d))%2=0 ∧
    ds a P (max (i-m) (min i d)) i%2=0
  else (bit P (2*a)+cs a P (min i d) i)%2=0 ∧ ds a P (i-m) i%2=0)

theorem listB (g : F a c r d m s) (k : Stock a c d m P) (h : i<a) :
    win a c d m P (a+i) ↔ selectB a r d m P i := by
  by_cases w : d+2≤m+i ∧ i<r ∧ (i%2=1 ∨ d<i)
  · rw [selectB,and_iff_right w.1,and_iff_right w.2.1,and_iff_right w.2.2]
    split
    · exact edgeWindow g k ‹_› w.1 w.2.1 w.2.2
    exact standardWindow g k ‹_› w.1 w.2.1 w.2.2
  refine iff_of_false (fun v=>?_ ) (fun q=>w ⟨q.1,q.2.1,q.2.2.1⟩)
  by_cases l : r≤i
  · exact (k.tail g l h).blocks v.2
  by_cases u : i+m<d+2
  · exact (early g k u).blocks v.2
  exact (earlyEven g k (i:=i) (by omega) (by omega) (by omega)).blocks v.2

#print axioms listB
end
end EvenG
