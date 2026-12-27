import CFanSafety
import CFanFlagA
import CFanFlagB
import CFanFlagC
import CFanFlagD
import CFanFlagEnd
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

def atFlags (i : Nat) := if i=4 then flags4 else if i=6 then flags6 else if i=8 then flags8 else flags10
def tailValue (a p : Nat) (P : Pos) :=
  ((phase a p P p).hit || ((phase a p P p).seenF && !present P p)).toNat

theorem headTag (P : Pos) : Tagged flags4 (phase a p P 4) (run (feed P) (first a p) 2) := by
  exact flag3 (phase a p P 3) (entry a p 3 P) _ <|
    flag2 (phase a p P 2) (entry a p 2 P) _ <|
    flag1 (phase a p P 1) (entry a p 1 P) _ <|
    flag0 (init9 a p P) (entry a p 0 P) _ <|
    seed (present P (a-3)) (present P (2*a-3)) (present P (p+1))
      (present P (a-3+1)) (present P (2*a-3+1)) (present P (p+1+1))
      (present P (a-3+2)) (present P (2*a-3+2)) (present P (p+1+2))

theorem twoFlags (lo : 4≤i) (ev : i%2=0) (h : Tagged (atFlags i) (phase a p P i) v) :
    Tagged (atFlags (i+2)) (phase a p P (i+2))
      (run (feed P) (⟨forkAt i,branch,1⟩ :: block a p i) v) := by
  rcases (show i=4 ∨ i=6 ∨ i=8 ∨ 10≤i by omega) with rfl|rfl|rfl|z
  · exact flag5 _ (entry a p 5 P) _ (flag4 _ (entry a p 4 P) _ h)
  · exact flag7 _ (entry a p 7 P) _ (flag6 _ (entry a p 6 P) _ h)
  · exact flag9 _ (entry a p 9 P) _ (flag8 _ (entry a p 8 P) _ h)
  simp only [atFlags,forkAt,block,ite_eq_right (show i≠4 by omega),
    ite_eq_right (show i≠6 by omega),ite_eq_right (show i≠8 by omega),
    ite_eq_right (show i+2≠4 by omega),ite_eq_right (show i+2≠6 by omega),
    ite_eq_right (show i+2≠8 by omega)] at h ⊢
  rw [phase,phase,show decide ((i+1)%2=1)=true by simp; omega,
    show decide (i%2=1)=false by simp; omega]
  exact flag11 _ (entry a p (i+1) P) _ (flag10 _ (entry a p i P) _ h)

theorem allTail (lo : 4≤i) (ev : i%2=0) (w : p=i+2*n)
    (h : Tagged (atFlags i) (phase a p P i) v) : run (feed P) (rest a p i n) v = tailValue a p P := by
  induction n generalizing i v with
  | zero =>
    have t : EndLink (atFlags i) (forkAt i) := by
      unfold atFlags forkAt
      split
      · exact stop4
      split
      · exact stop6
      split
      · exact stop8
      exact stop10
    have b : i=p := by omega
    subst i
    exact t _ _ (present P p) h
  | succ n ih =>
    rw [rest,←List.cons_append,runAppend]
    exact ih (i:=i+2) (by omega) (by omega) (by omega) (twoFlags lo ev h)

theorem badEq (v : Legal a p P) (size : p=4+2*n) :
    bad a p n P ↔ EvenCut.earlier a (p+4) P := by
  unfold bad accepts word
  rw [runAppend,allTail (i:=4) (by decide) (by decide) size (headTag P)]
  have h := phaseReads v (Nat.le_refl p)
  have f : ((phase a p P p).seenF && !present P p)=false := by
    by_cases q : (phase a p P p).seenF=true
    · obtain ⟨i,b,u⟩ := h.someF q
      have := v.wide
      have m := v.closed p _ (by unfold ground; omega) u (by unfold D; omega)
      simp [m]
    simp [q]
  unfold tailValue
  rw [f,Bool.or_false]
  simp only [Bool.toNat_eq_one,h.earlier,witness,EvenCut.earlier,Nat.add_le_add_iff_right]
#print axioms badEq

end
end Current.Fan
