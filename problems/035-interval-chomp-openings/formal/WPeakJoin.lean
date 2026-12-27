import WPeakBegin
import WPeakTail
import WPeakRepeat
namespace Current.Wide.Peak
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

theorem rest (a p i r k : Nat) :
    Path key (pg r) (book r) (rank r) (band a p i (2*k)) P114 B114 57 := by
  induction k generalizing i r with
  | zero => exact cap r
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,bandBoth]
    exact (two r).along (ih (i+2) (r+1))

theorem certificate (s : Size a p n g) (en : n%2=0) (ep : p%2=0) :
    Paper key P0 B0 3 (word a p n g) := by
  have := s.start
  have v : p-1=3+2*(p/2-2) := by omega
  have m := rest a p 3 0 (p/2-2)
  have h := ((initialBand (a:=a) (p:=p)).along (m.along (tail s en ep))) [] (done finish endB)
  rw [word,v,bandBoth]
  simpa only [List.append_assoc,List.append_nil] using h
#print axioms certificate
end
end Current.Wide.Peak

