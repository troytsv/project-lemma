import CFanTargets
import CFanTransport
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

def here (i : Nat) := if i=4 then pool4 else if i=6 then pool6 else if i=8 then pool8 else pool10
variable {path : Nat → Mode} {outcome : Bool}

theorem Pattern.head (h : Pattern a p P path outcome) (lo : 4≤p) :
    run (feed P) (first a p) 3 ∈ pool4 (path 4) := by
  have m := initialPath a p P _ h.begin
  have m0 := advance0 (path 0) (path 1) (entry a p 0 P) _ m (h.step 0 (by omega))
  have m1 := advance1 (path 1) (path 2) (entry a p 1 P) _ m0 (h.step 1 (by omega))
  have m2 := advance2 (path 2) (path 3) (entry a p 2 P) _ m1 (h.step 2 (by omega))
  have m3 := advance3 (path 3) (path 4) (entry a p 3 P) _ m2 (h.step 3 (by omega))
  exact m3

theorem Pattern.pair (h : Pattern a p P path outcome)
    (hi : 4≤i) (ev : i%2=0) (b : i+2≤p) (k : v∈here i (path i)) :
    run (feed P) (⟨forkAt i,branch,1⟩ :: block a p i) v ∈ here (i+2) (path (i+2)) := by
  have m := h.step i (by omega)
  have s := h.step (i+1) (by omega)
  rcases (show i=4 ∨ i=6 ∨ i=8 ∨ 10≤i by omega) with rfl|rfl|rfl|z
  · have t := advance4 (path 4) (path 5) (entry a p 4 P) v k m
    have y := advance5 (path 5) (path 6) (entry a p 5 P) _ t s
    exact y
  · have t := advance6 (path 6) (path 7) (entry a p 6 P) v k m
    have y := advance7 (path 7) (path 8) (entry a p 7 P) _ t s
    exact y
  · have t := advance8 (path 8) (path 9) (entry a p 8 P) v k m
    have y := advance9 (path 9) (path 10) (entry a p 9 P) _ t s
    exact y
  simp only [here,forkAt,block,ite_eq_right (show i≠4 by omega),
    ite_eq_right (show i≠6 by omega),ite_eq_right (show i≠8 by omega),
    ite_eq_right (show i+2≠4 by omega),ite_eq_right (show i+2≠6 by omega),
    ite_eq_right (show i+2≠8 by omega)] at k ⊢
  rw [show decide (i=0)=false by simp; omega,show decide (i%2=1)=false by simp; omega] at m
  rw [show decide (i+1=0)=false by simp,show decide ((i+1)%2=1)=true by simp; omega] at s
  have t := advance10 (path i) (path (i+1)) (entry a p i P) v k m
  have y := advance11 (path (i+1)) (path (i+2)) (entry a p (i+1) P) _ t s
  exact y

theorem Pattern.tail (h : Pattern a p P path outcome)
    (hi : 4≤i) (ev : i%2=0) (size : p=i+2*n) (k : v∈here i (path i)) :
    run (feed P) (rest a p i n) v = outcome.toNat := by
  induction n generalizing i v with
  | zero =>
    have t : StopAt (here i) (forkAt i) := by
      unfold here forkAt
      split
      · exact exit4
      split
      · exact exit6
      split
      · exact exit8
      exact exit10
    have b : i=p := by omega
    subst i
    exact t _ _ _ _ k h.endPt
  | succ n ih =>
    rw [rest,←List.cons_append,runAppend]
    exact ih (i:=i+2) (by omega) (by omega) (by omega) (h.pair hi ev (by omega) k)

theorem Pattern.read (h : Pattern a p P path outcome) (size : p=4+2*n) :
    run (feed P) (word a p n) 3 = outcome.toNat := by
  rw [word,runAppend]
  exact h.tail (i:=4) (by decide) (by decide) size (h.head (by omega))

theorem Pattern.result (lo : 4≤p) (even : p%2=0) (w : 4*p+14≤a)
    (ea : a%2=0) (t : u≤p) (h : Pattern a p (short a p u (foldL a p v)) path outcome) :
    Loss a (p+4) (EvenCut.earlier a (p+4)) (long a p u v) ↔ outcome=true := by
  have size : p=4+2*(p/2-2) := by omega
  rw [shrink size w ea t,accepts,h.read size,Bool.toNat_eq_one]
#print axioms Pattern.result

end
end Current.Fan
