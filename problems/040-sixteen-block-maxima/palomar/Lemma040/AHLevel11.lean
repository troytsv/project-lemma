module

public import Lemma040.AHPart11x00

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 12000000

namespace Cov.HighSuffix.All

theorem d11p1648 : Ready 11 t11p1648 := close (noTail 12) pass11p1648
theorem d11p1664 : Ready 11 t11p1664 := close (noTail 12) pass11p1664

theorem d11 : Ready 11 t11 :=
  (Ready.join (i := 1664) d11p1648 d11p1664)

end Cov.HighSuffix.All
