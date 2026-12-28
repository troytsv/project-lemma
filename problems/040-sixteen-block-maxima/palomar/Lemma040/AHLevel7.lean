module

public import Lemma040.AHPart7x00
public import Lemma040.AHPart7x01
public import Lemma040.AHPart7x02
public import Lemma040.AHPart7x03
public import Lemma040.AHPart7x04
public import Lemma040.AHPart7x05
public import Lemma040.AHPart7x06
public import Lemma040.AHPart7x07
public import Lemma040.AHPart7x08
public import Lemma040.AHPart7x09
public import Lemma040.AHLevel8

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 12000000

namespace Cov.HighSuffix.All

theorem d7p242 : Ready 7 t7p242 := close d8.tail pass7p242
theorem d7p250 : Ready 7 t7p250 := close d8.tail pass7p250
theorem d7p266 : Ready 7 t7p266 := close d8.tail pass7p266
theorem d7p271 : Ready 7 t7p271 := close d8.tail pass7p271
theorem d7p282 : Ready 7 t7p282 := close d8.tail pass7p282
theorem d7p288 : Ready 7 t7p288 := close d8.tail pass7p288
theorem d7p302 : Ready 7 t7p302 := close d8.tail pass7p302
theorem d7p312 : Ready 7 t7p312 := close d8.tail pass7p312
theorem d7p324 : Ready 7 t7p324 := close d8.tail pass7p324
theorem d7p336 : Ready 7 t7p336 := close d8.tail pass7p336
theorem d7p354 : Ready 7 t7p354 := close d8.tail pass7p354
theorem d7p371 : Ready 7 t7p371 := close d8.tail pass7p371
theorem d7p389 : Ready 7 t7p389 := close d8.tail pass7p389
theorem d7p407 : Ready 7 t7p407 := close d8.tail pass7p407
theorem d7p417 : Ready 7 t7p417 := close d8.tail pass7p417
theorem d7p422 : Ready 7 t7p422 := close d8.tail pass7p422
theorem d7p428 : Ready 7 t7p428 := close d8.tail pass7p428
theorem d7p433 : Ready 7 t7p433 := close d8.tail pass7p433
theorem d7p438 : Ready 7 t7p438 := close d8.tail pass7p438
theorem d7p453 : Ready 7 t7p453 := close d8.tail pass7p453
theorem d7p455 : Ready 7 t7p455 := close d8.tail pass7p455
theorem d7p473 : Ready 7 t7p473 := close d8.tail pass7p473
theorem d7p490 : Ready 7 t7p490 := close d8.tail pass7p490
theorem d7p505 : Ready 7 t7p505 := close d8.tail pass7p505
theorem d7p523 : Ready 7 t7p523 := close d8.tail pass7p523
theorem d7p539 : Ready 7 t7p539 := close d8.tail pass7p539
theorem d7p555 : Ready 7 t7p555 := close d8.tail pass7p555
theorem d7p572 : Ready 7 t7p572 := close d8.tail pass7p572
theorem d7p587 : Ready 7 t7p587 := close d8.tail pass7p587
theorem d7p590 : Ready 7 t7p590 := close d8.tail pass7p590
theorem d7p608 : Ready 7 t7p608 := close d8.tail pass7p608
theorem d7p624 : Ready 7 t7p624 := close d8.tail pass7p624
theorem d7p641 : Ready 7 t7p641 := close d8.tail pass7p641
theorem d7p657 : Ready 7 t7p657 := close d8.tail pass7p657
theorem d7p673 : Ready 7 t7p673 := close d8.tail pass7p673

theorem d7 : Ready 7 t7 :=
  (Ready.join (i := 433) (Ready.join (i := 324) (Ready.join (i := 282) (Ready.join (i := 266) (Ready.join (i := 250) d7p242 d7p250) (Ready.join (i := 271) d7p266 d7p271)) (Ready.join (i := 302) (Ready.join (i := 288) d7p282 d7p288) (Ready.join (i := 312) d7p302 d7p312))) (Ready.join (i := 389) (Ready.join (i := 354) (Ready.join (i := 336) d7p324 d7p336) (Ready.join (i := 371) d7p354 d7p371)) (Ready.join (i := 417) (Ready.join (i := 407) d7p389 d7p407) (Ready.join (i := 422) d7p417 (Ready.join (i := 428) d7p422 d7p428))))) (Ready.join (i := 555) (Ready.join (i := 473) (Ready.join (i := 453) (Ready.join (i := 438) d7p433 d7p438) (Ready.join (i := 455) d7p453 d7p455)) (Ready.join (i := 505) (Ready.join (i := 490) d7p473 d7p490) (Ready.join (i := 523) d7p505 (Ready.join (i := 539) d7p523 d7p539)))) (Ready.join (i := 608) (Ready.join (i := 587) (Ready.join (i := 572) d7p555 d7p572) (Ready.join (i := 590) d7p587 d7p590)) (Ready.join (i := 641) (Ready.join (i := 624) d7p608 d7p624) (Ready.join (i := 657) d7p641 (Ready.join (i := 673) d7p657 d7p673))))))

end Cov.HighSuffix.All
