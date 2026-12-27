import WBayBegin
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

theorem straight (a p i k : Nat) : Route P21 B21 Z21 79
    (longRun a p i (2*k)) (fun P=>reads p P i (2*k)) P28 B28 Z28 79 := by
  induction k generalizing i with
  | zero => exact longOff
  | succ k ih =>
    have h := (longLap (a:=a) (p:=p) (i:=i)).glueWith (ih (i+2))
    unfold glue at h
    rw [Nat.mul_succ,Nat.add_comm,longApp]
    simpa only [readsApp (j:=2) (k:=2*k)] using h

theorem doubles (a p i k : Nat) : Route P39 B39 Z39 84
    (shortRun a p i (2*k)) (fun _=>[]) P44 B44 Z44 84 := by
  induction k generalizing i with
  | zero => exact shortOff
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,shortApp]
    exact shortLap.glueWith (ih (i+2))

theorem firstSide (a p n : Nat) (h : 7+2*k+3=n) : Route P0 B0 Z0 3
    (start3 a p ++ (longRun a p 3 (n-3) ++ shortRun a p n 1))
    (fun P=>reads p P 0 n) P39 B39 Z39 84 := by
  have v := (initial (a:=a) (p:=p)).glueWith ((straight a p 7 k).glueWith (crossing (a:=a) (p:=p) (n:=n) (i:=7+2*k)))
  unfold glue at v
  have r (P : Pos) : reads p P 0 n =
      reads p P 0 7 ++ (reads p P 7 (2*k) ++ reads p P (7+2*k) 3) := by
    rw [←h,readsApp (j:=7+2*k),readsApp (j:=7)]
    simp only [Nat.zero_add,List.append_assoc]
  rw [show n-3=4+(2*k+3) by omega,longApp (j:=4),longApp (j:=2*k)]
  simpa only [List.append_assoc,r] using v

theorem mainSide (s : Size a p n g) : Route P0 B0 Z0 3
    (start3 a p ++ (longRun a p 3 (n-3) ++ (shortRun a p n (g-3-n) ++ bend a p g)))
    (fun P=>reads p P 0 n ++ headers a P) P55 B55 Z55 167 := by
  have := s.low;have := s.left;have := s.right;have := s.ae;have := s.pe;have := s.wide
  let k := (n-10)/2
  let j := (p-4)/2
  have u := (firstSide a p n (k:=k) (by unfold k;omega)).glueWith
    ((doubles a p (n+1) j).glueWith (turn (a:=a) (p:=p) (i:=n+1+2*j) (g:=g)))
  unfold glue at u
  rw [show g-3-n=1+(2*j+1) by unfold j;omega,shortApp (j:=1),shortApp (j:=2*j)]
  simpa only [List.nil_append,List.append_assoc] using u
#print axioms mainSide
end
end Current.Wide.Bay

