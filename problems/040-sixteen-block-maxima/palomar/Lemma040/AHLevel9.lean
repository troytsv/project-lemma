module

public import Lemma040.AHPart9x00
public import Lemma040.AHPart9x01
public import Lemma040.AHPart9x02
public import Lemma040.AHPart9x03
public import Lemma040.AHPart9x04
public import Lemma040.AHLevel10

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 12000000

namespace Cov.HighSuffix.All

theorem d9p1242 : Ready 9 t9p1242 := close d10.tail pass9p1242
theorem d9p1258 : Ready 9 t9p1258 := close d10.tail pass9p1258
theorem d9p1276 : Ready 9 t9p1276 := close d10.tail pass9p1276
theorem d9p1293 : Ready 9 t9p1293 := close d10.tail pass9p1293
theorem d9p1310 : Ready 9 t9p1310 := close d10.tail pass9p1310
theorem d9p1327 : Ready 9 t9p1327 := close d10.tail pass9p1327
theorem d9p1343 : Ready 9 t9p1343 := close d10.tail pass9p1343
theorem d9p1359 : Ready 9 t9p1359 := close d10.tail pass9p1359
theorem d9p1376 : Ready 9 t9p1376 := close d10.tail pass9p1376
theorem d9p1393 : Ready 9 t9p1393 := close d10.tail pass9p1393
theorem d9p1410 : Ready 9 t9p1410 := close d10.tail pass9p1410
theorem d9p1426 : Ready 9 t9p1426 := close d10.tail pass9p1426
theorem d9p1443 : Ready 9 t9p1443 := close d10.tail pass9p1443
theorem d9p1459 : Ready 9 t9p1459 := close d10.tail pass9p1459
theorem d9p1475 : Ready 9 t9p1475 := close d10.tail pass9p1475
theorem d9p1491 : Ready 9 t9p1491 := close d10.tail pass9p1491
theorem d9p1507 : Ready 9 t9p1507 := close d10.tail pass9p1507

theorem d9 : Ready 9 t9 :=
  (Ready.join (i := 1376) (Ready.join (i := 1310) (Ready.join (i := 1276) (Ready.join (i := 1258) d9p1242 d9p1258) (Ready.join (i := 1293) d9p1276 d9p1293)) (Ready.join (i := 1343) (Ready.join (i := 1327) d9p1310 d9p1327) (Ready.join (i := 1359) d9p1343 d9p1359))) (Ready.join (i := 1443) (Ready.join (i := 1410) (Ready.join (i := 1393) d9p1376 d9p1393) (Ready.join (i := 1426) d9p1410 d9p1426)) (Ready.join (i := 1475) (Ready.join (i := 1459) d9p1443 d9p1459) (Ready.join (i := 1491) d9p1475 (Ready.join (i := 1507) d9p1491 d9p1507)))))

end Cov.HighSuffix.All
