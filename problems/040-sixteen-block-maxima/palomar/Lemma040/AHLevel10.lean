module

public import Lemma040.AHPart10x00
public import Lemma040.AHPart10x01
public import Lemma040.AHLevel11

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 12000000

namespace Cov.HighSuffix.All

theorem d10p1519 : Ready 10 t10p1519 := close d11.tail pass10p1519
theorem d10p1535 : Ready 10 t10p1535 := close d11.tail pass10p1535
theorem d10p1551 : Ready 10 t10p1551 := close d11.tail pass10p1551
theorem d10p1569 : Ready 10 t10p1569 := close d11.tail pass10p1569
theorem d10p1585 : Ready 10 t10p1585 := close d11.tail pass10p1585
theorem d10p1601 : Ready 10 t10p1601 := close d11.tail pass10p1601
theorem d10p1618 : Ready 10 t10p1618 := close d11.tail pass10p1618
theorem d10p1634 : Ready 10 t10p1634 := close d11.tail pass10p1634

theorem d10 : Ready 10 t10 :=
  (Ready.join (i := 1585) (Ready.join (i := 1551) (Ready.join (i := 1535) d10p1519 d10p1535) (Ready.join (i := 1569) d10p1551 d10p1569)) (Ready.join (i := 1618) (Ready.join (i := 1601) d10p1585 d10p1601) (Ready.join (i := 1634) d10p1618 d10p1634)))

end Cov.HighSuffix.All
