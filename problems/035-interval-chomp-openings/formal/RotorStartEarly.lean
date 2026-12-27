import RotorStart
namespace Interval.Rotor.Start
open Verify Scan
variable {F:Form} {a k b t i j p q r : Nat}
variable {B D : Matrix} {family : Nat → Matrix}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
theorem early (ha:Fits F a) (hl:4≤F.last) (ok:Labels F family)
    (q:Nat) (l:1≤q) (u:q≤F.last-3) (i:Nat) (h:i<a) (e:q=1→i+F.c≤a) :
    ¬predicts F family a q (fun j=>q+cap F a i j) := by
  obtain ⟨D,v⟩:=ok q l (by omega)
  intro x
  have z:=(accepted ha h e (by omega) v).mp x
  omega
#print axioms early
end Interval.Rotor.Start
