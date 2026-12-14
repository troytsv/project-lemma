module

public import Design012.Rows

@[expose] public section

namespace Design13
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem full_of_mod (x : Bool) :
    (x.toNat+x.toNat+x.toNat+x.toNat+x.toNat+x.toNat)%5 = 1 → x.toNat = 1 := by
  cases x <;> decide

theorem all_fixed (b : Nat → Bool) (hd : IsDesign b)
    (hs : ∀ m, b (rotate m) = b m) :
    (b 2016).toNat = 1 ∧ (b 3040).toNat = 1 ∧ (b 3552).toNat = 1 ∧ (b 3808).toNat = 1 ∧ (b 3936).toNat = 1 ∧ (b 4000).toNat = 1 ∧ (b 4032).toNat = 1 ∧ (b 5088).toNat = 1 ∧ (b 5600).toNat = 1 ∧ (b 5856).toNat = 1 ∧ (b 5984).toNat = 1 ∧ (b 6048).toNat = 1 ∧ (b 6080).toNat = 1 ∧ (b 6624).toNat = 1 ∧ (b 6880).toNat = 1 ∧ (b 7008).toNat = 1 ∧ (b 7072).toNat = 1 ∧ (b 7104).toNat = 1 ∧ (b 7392).toNat = 1 ∧ (b 7520).toNat = 1 ∧ (b 7584).toNat = 1 ∧ (b 7616).toNat = 1 ∧ (b 7776).toNat = 1 ∧ (b 7840).toNat = 1 ∧ (b 7872).toNat = 1 ∧ (b 7968).toNat = 1 ∧ (b 8000).toNat = 1 ∧ (b 8064).toNat = 1 := by
  have m480 := mod480 b (row_eq b hd hs 480 (by decide) (by decide))
  have m736 := mod736 b (row_eq b hd hs 736 (by decide) (by decide))
  have m864 := mod864 b (row_eq b hd hs 864 (by decide) (by decide))
  have m928 := mod928 b (row_eq b hd hs 928 (by decide) (by decide))
  have m960 := mod960 b (row_eq b hd hs 960 (by decide) (by decide))
  have m1248 := mod1248 b (row_eq b hd hs 1248 (by decide) (by decide))
  have m1376 := mod1376 b (row_eq b hd hs 1376 (by decide) (by decide))
  have m1440 := mod1440 b (row_eq b hd hs 1440 (by decide) (by decide))
  have m1472 := mod1472 b (row_eq b hd hs 1472 (by decide) (by decide))
  have m1632 := mod1632 b (row_eq b hd hs 1632 (by decide) (by decide))
  have m1696 := mod1696 b (row_eq b hd hs 1696 (by decide) (by decide))
  have m1728 := mod1728 b (row_eq b hd hs 1728 (by decide) (by decide))
  have m1824 := mod1824 b (row_eq b hd hs 1824 (by decide) (by decide))
  have m1856 := mod1856 b (row_eq b hd hs 1856 (by decide) (by decide))
  have m1920 := mod1920 b (row_eq b hd hs 1920 (by decide) (by decide))
  have m2272 := mod2272 b (row_eq b hd hs 2272 (by decide) (by decide))
  have m2400 := mod2400 b (row_eq b hd hs 2400 (by decide) (by decide))
  have m2464 := mod2464 b (row_eq b hd hs 2464 (by decide) (by decide))
  have m2496 := mod2496 b (row_eq b hd hs 2496 (by decide) (by decide))
  have m2656 := mod2656 b (row_eq b hd hs 2656 (by decide) (by decide))
  have m2720 := mod2720 b (row_eq b hd hs 2720 (by decide) (by decide))
  have m2752 := mod2752 b (row_eq b hd hs 2752 (by decide) (by decide))
  have m2848 := mod2848 b (row_eq b hd hs 2848 (by decide) (by decide))
  have m2880 := mod2880 b (row_eq b hd hs 2880 (by decide) (by decide))
  have m2944 := mod2944 b (row_eq b hd hs 2944 (by decide) (by decide))
  have m3168 := mod3168 b (row_eq b hd hs 3168 (by decide) (by decide))
  have m3232 := mod3232 b (row_eq b hd hs 3232 (by decide) (by decide))
  have m3264 := mod3264 b (row_eq b hd hs 3264 (by decide) (by decide))
  have m3360 := mod3360 b (row_eq b hd hs 3360 (by decide) (by decide))
  have m3392 := mod3392 b (row_eq b hd hs 3392 (by decide) (by decide))
  have m3456 := mod3456 b (row_eq b hd hs 3456 (by decide) (by decide))
  have m3616 := mod3616 b (row_eq b hd hs 3616 (by decide) (by decide))
  have m3648 := mod3648 b (row_eq b hd hs 3648 (by decide) (by decide))
  have m3712 := mod3712 b (row_eq b hd hs 3712 (by decide) (by decide))
  have m3840 := mod3840 b (row_eq b hd hs 3840 (by decide) (by decide))
  have m4320 := mod4320 b (row_eq b hd hs 4320 (by decide) (by decide))
  have m4448 := mod4448 b (row_eq b hd hs 4448 (by decide) (by decide))
  have m4512 := mod4512 b (row_eq b hd hs 4512 (by decide) (by decide))
  have m4544 := mod4544 b (row_eq b hd hs 4544 (by decide) (by decide))
  have m4704 := mod4704 b (row_eq b hd hs 4704 (by decide) (by decide))
  have m4768 := mod4768 b (row_eq b hd hs 4768 (by decide) (by decide))
  have m4800 := mod4800 b (row_eq b hd hs 4800 (by decide) (by decide))
  have m4896 := mod4896 b (row_eq b hd hs 4896 (by decide) (by decide))
  have m4928 := mod4928 b (row_eq b hd hs 4928 (by decide) (by decide))
  have m4992 := mod4992 b (row_eq b hd hs 4992 (by decide) (by decide))
  have m5216 := mod5216 b (row_eq b hd hs 5216 (by decide) (by decide))
  have m5280 := mod5280 b (row_eq b hd hs 5280 (by decide) (by decide))
  have m5312 := mod5312 b (row_eq b hd hs 5312 (by decide) (by decide))
  have m5408 := mod5408 b (row_eq b hd hs 5408 (by decide) (by decide))
  have m5440 := mod5440 b (row_eq b hd hs 5440 (by decide) (by decide))
  have m5504 := mod5504 b (row_eq b hd hs 5504 (by decide) (by decide))
  have m5664 := mod5664 b (row_eq b hd hs 5664 (by decide) (by decide))
  have m5696 := mod5696 b (row_eq b hd hs 5696 (by decide) (by decide))
  have m5760 := mod5760 b (row_eq b hd hs 5760 (by decide) (by decide))
  have m5888 := mod5888 b (row_eq b hd hs 5888 (by decide) (by decide))
  have m6240 := mod6240 b (row_eq b hd hs 6240 (by decide) (by decide))
  have m6304 := mod6304 b (row_eq b hd hs 6304 (by decide) (by decide))
  have m6336 := mod6336 b (row_eq b hd hs 6336 (by decide) (by decide))
  have m6432 := mod6432 b (row_eq b hd hs 6432 (by decide) (by decide))
  have m6464 := mod6464 b (row_eq b hd hs 6464 (by decide) (by decide))
  have m6528 := mod6528 b (row_eq b hd hs 6528 (by decide) (by decide))
  have m6688 := mod6688 b (row_eq b hd hs 6688 (by decide) (by decide))
  have m6720 := mod6720 b (row_eq b hd hs 6720 (by decide) (by decide))
  have m6784 := mod6784 b (row_eq b hd hs 6784 (by decide) (by decide))
  have m6912 := mod6912 b (row_eq b hd hs 6912 (by decide) (by decide))
  have m7200 := mod7200 b (row_eq b hd hs 7200 (by decide) (by decide))
  have m7232 := mod7232 b (row_eq b hd hs 7232 (by decide) (by decide))
  have m7296 := mod7296 b (row_eq b hd hs 7296 (by decide) (by decide))
  have m7424 := mod7424 b (row_eq b hd hs 7424 (by decide) (by decide))
  have m7680 := mod7680 b (row_eq b hd hs 7680 (by decide) (by decide))
  have t0 : (b 3040).toNat + (b 7104).toNat + (b 7072).toNat = (b 2016).toNat + (b 6080).toNat + (b 6048).toNat := by
    apply three_equal ((b 8064).toNat + (b 4032).toNat + (b 4000).toNat) (b 3040) (b 7104) (b 7072) (b 2016) (b 6080) (b 6048)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2944
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1920
  have t1 : (b 3040).toNat + (b 7104).toNat + (b 7008).toNat = (b 2016).toNat + (b 6080).toNat + (b 5984).toNat := by
    apply three_equal ((b 8000).toNat + (b 4032).toNat + (b 3936).toNat) (b 3040) (b 7104) (b 7008) (b 2016) (b 6080) (b 5984)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2880
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1856
  have t2 : (b 3040).toNat + (b 7072).toNat + (b 7008).toNat = (b 2016).toNat + (b 6048).toNat + (b 5984).toNat := by
    apply three_equal ((b 7968).toNat + (b 4000).toNat + (b 3936).toNat) (b 3040) (b 7072) (b 7008) (b 2016) (b 6048) (b 5984)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2848
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1824
  have t3 : (b 7104).toNat + (b 7072).toNat + (b 7008).toNat = (b 6080).toNat + (b 6048).toNat + (b 5984).toNat := by
    apply three_equal ((b 8064).toNat + (b 8000).toNat + (b 7968).toNat) (b 7104) (b 7072) (b 7008) (b 6080) (b 6048) (b 5984)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6912
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5888
  have link3040 := one_equal (b 3040).toNat (b 7104).toNat (b 7072).toNat (b 7008).toNat (b 2016).toNat (b 6080).toNat (b 6048).toNat (b 5984).toNat t0 t1 t2 t3
  have e3040 := link3040
  have t4 : (b 3552).toNat + (b 7616).toNat + (b 7584).toNat = (b 2016).toNat + (b 6080).toNat + (b 6048).toNat := by
    apply three_equal ((b 8064).toNat + (b 4032).toNat + (b 4000).toNat) (b 3552) (b 7616) (b 7584) (b 2016) (b 6080) (b 6048)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3456
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1920
  have t5 : (b 3552).toNat + (b 7616).toNat + (b 7520).toNat = (b 2016).toNat + (b 6080).toNat + (b 5984).toNat := by
    apply three_equal ((b 8000).toNat + (b 4032).toNat + (b 3936).toNat) (b 3552) (b 7616) (b 7520) (b 2016) (b 6080) (b 5984)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3392
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1856
  have t6 : (b 3552).toNat + (b 7584).toNat + (b 7520).toNat = (b 2016).toNat + (b 6048).toNat + (b 5984).toNat := by
    apply three_equal ((b 7968).toNat + (b 4000).toNat + (b 3936).toNat) (b 3552) (b 7584) (b 7520) (b 2016) (b 6048) (b 5984)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3360
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1824
  have t7 : (b 7616).toNat + (b 7584).toNat + (b 7520).toNat = (b 6080).toNat + (b 6048).toNat + (b 5984).toNat := by
    apply three_equal ((b 8064).toNat + (b 8000).toNat + (b 7968).toNat) (b 7616) (b 7584) (b 7520) (b 6080) (b 6048) (b 5984)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7424
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5888
  have link3552 := one_equal (b 3552).toNat (b 7616).toNat (b 7584).toNat (b 7520).toNat (b 2016).toNat (b 6080).toNat (b 6048).toNat (b 5984).toNat t4 t5 t6 t7
  have e3552 := link3552
  have t8 : (b 3808).toNat + (b 7872).toNat + (b 7840).toNat = (b 2016).toNat + (b 6080).toNat + (b 6048).toNat := by
    apply three_equal ((b 8064).toNat + (b 4032).toNat + (b 4000).toNat) (b 3808) (b 7872) (b 7840) (b 2016) (b 6080) (b 6048)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3712
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1920
  have t9 : (b 3808).toNat + (b 7872).toNat + (b 7776).toNat = (b 2016).toNat + (b 6080).toNat + (b 5984).toNat := by
    apply three_equal ((b 8000).toNat + (b 4032).toNat + (b 3936).toNat) (b 3808) (b 7872) (b 7776) (b 2016) (b 6080) (b 5984)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3648
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1856
  have t10 : (b 3808).toNat + (b 7840).toNat + (b 7776).toNat = (b 2016).toNat + (b 6048).toNat + (b 5984).toNat := by
    apply three_equal ((b 7968).toNat + (b 4000).toNat + (b 3936).toNat) (b 3808) (b 7840) (b 7776) (b 2016) (b 6048) (b 5984)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3616
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1824
  have t11 : (b 7872).toNat + (b 7840).toNat + (b 7776).toNat = (b 6080).toNat + (b 6048).toNat + (b 5984).toNat := by
    apply three_equal ((b 8064).toNat + (b 8000).toNat + (b 7968).toNat) (b 7872) (b 7840) (b 7776) (b 6080) (b 6048) (b 5984)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7680
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5888
  have link3808 := one_equal (b 3808).toNat (b 7872).toNat (b 7840).toNat (b 7776).toNat (b 2016).toNat (b 6080).toNat (b 6048).toNat (b 5984).toNat t8 t9 t10 t11
  have e3808 := link3808
  have t12 : (b 3936).toNat + (b 8000).toNat + (b 7968).toNat = (b 2016).toNat + (b 6080).toNat + (b 6048).toNat := by
    apply three_equal ((b 8064).toNat + (b 4032).toNat + (b 4000).toNat) (b 3936) (b 8000) (b 7968) (b 2016) (b 6080) (b 6048)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3840
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1920
  have t13 : (b 3936).toNat + (b 8000).toNat + (b 7776).toNat = (b 2016).toNat + (b 6080).toNat + (b 5856).toNat := by
    apply three_equal ((b 7872).toNat + (b 4032).toNat + (b 3808).toNat) (b 3936) (b 8000) (b 7776) (b 2016) (b 6080) (b 5856)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3648
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1728
  have t14 : (b 3936).toNat + (b 7968).toNat + (b 7776).toNat = (b 2016).toNat + (b 6048).toNat + (b 5856).toNat := by
    apply three_equal ((b 7840).toNat + (b 4000).toNat + (b 3808).toNat) (b 3936) (b 7968) (b 7776) (b 2016) (b 6048) (b 5856)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3616
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1696
  have t15 : (b 8000).toNat + (b 7968).toNat + (b 7776).toNat = (b 6080).toNat + (b 6048).toNat + (b 5856).toNat := by
    apply three_equal ((b 8064).toNat + (b 7872).toNat + (b 7840).toNat) (b 8000) (b 7968) (b 7776) (b 6080) (b 6048) (b 5856)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7680
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5760
  have link3936 := one_equal (b 3936).toNat (b 8000).toNat (b 7968).toNat (b 7776).toNat (b 2016).toNat (b 6080).toNat (b 6048).toNat (b 5856).toNat t12 t13 t14 t15
  have e3936 := link3936
  have t16 : (b 4000).toNat + (b 8064).toNat + (b 7968).toNat = (b 2016).toNat + (b 6080).toNat + (b 5984).toNat := by
    apply three_equal ((b 8000).toNat + (b 4032).toNat + (b 3936).toNat) (b 4000) (b 8064) (b 7968) (b 2016) (b 6080) (b 5984)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3840
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1856
  have t17 : (b 4000).toNat + (b 8064).toNat + (b 7840).toNat = (b 2016).toNat + (b 6080).toNat + (b 5856).toNat := by
    apply three_equal ((b 7872).toNat + (b 4032).toNat + (b 3808).toNat) (b 4000) (b 8064) (b 7840) (b 2016) (b 6080) (b 5856)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3712
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1728
  have t18 : (b 4000).toNat + (b 7968).toNat + (b 7840).toNat = (b 2016).toNat + (b 5984).toNat + (b 5856).toNat := by
    apply three_equal ((b 7776).toNat + (b 3936).toNat + (b 3808).toNat) (b 4000) (b 7968) (b 7840) (b 2016) (b 5984) (b 5856)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3616
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1632
  have t19 : (b 8064).toNat + (b 7968).toNat + (b 7840).toNat = (b 6080).toNat + (b 5984).toNat + (b 5856).toNat := by
    apply three_equal ((b 8000).toNat + (b 7872).toNat + (b 7776).toNat) (b 8064) (b 7968) (b 7840) (b 6080) (b 5984) (b 5856)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7680
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5696
  have link4000 := one_equal (b 4000).toNat (b 8064).toNat (b 7968).toNat (b 7840).toNat (b 2016).toNat (b 6080).toNat (b 5984).toNat (b 5856).toNat t16 t17 t18 t19
  have e4000 := link4000
  have t20 : (b 4032).toNat + (b 8064).toNat + (b 8000).toNat = (b 2016).toNat + (b 6048).toNat + (b 5984).toNat := by
    apply three_equal ((b 7968).toNat + (b 4000).toNat + (b 3936).toNat) (b 4032) (b 8064) (b 8000) (b 2016) (b 6048) (b 5984)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3840
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1824
  have t21 : (b 4032).toNat + (b 8064).toNat + (b 7872).toNat = (b 2016).toNat + (b 6048).toNat + (b 5856).toNat := by
    apply three_equal ((b 7840).toNat + (b 4000).toNat + (b 3808).toNat) (b 4032) (b 8064) (b 7872) (b 2016) (b 6048) (b 5856)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3712
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1696
  have t22 : (b 4032).toNat + (b 8000).toNat + (b 7872).toNat = (b 2016).toNat + (b 5984).toNat + (b 5856).toNat := by
    apply three_equal ((b 7776).toNat + (b 3936).toNat + (b 3808).toNat) (b 4032) (b 8000) (b 7872) (b 2016) (b 5984) (b 5856)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3648
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1632
  have t23 : (b 8064).toNat + (b 8000).toNat + (b 7872).toNat = (b 6048).toNat + (b 5984).toNat + (b 5856).toNat := by
    apply three_equal ((b 7968).toNat + (b 7840).toNat + (b 7776).toNat) (b 8064) (b 8000) (b 7872) (b 6048) (b 5984) (b 5856)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7680
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5664
  have link4032 := one_equal (b 4032).toNat (b 8064).toNat (b 8000).toNat (b 7872).toNat (b 2016).toNat (b 6048).toNat (b 5984).toNat (b 5856).toNat t20 t21 t22 t23
  have e4032 := link4032
  have t24 : (b 5088).toNat + (b 7104).toNat + (b 7072).toNat = (b 2016).toNat + (b 4032).toNat + (b 4000).toNat := by
    apply three_equal ((b 8064).toNat + (b 6080).toNat + (b 6048).toNat) (b 5088) (b 7104) (b 7072) (b 2016) (b 4032) (b 4000)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m4992
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1920
  have t25 : (b 5088).toNat + (b 7104).toNat + (b 7008).toNat = (b 2016).toNat + (b 4032).toNat + (b 3936).toNat := by
    apply three_equal ((b 8000).toNat + (b 6080).toNat + (b 5984).toNat) (b 5088) (b 7104) (b 7008) (b 2016) (b 4032) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m4928
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1856
  have t26 : (b 5088).toNat + (b 7072).toNat + (b 7008).toNat = (b 2016).toNat + (b 4000).toNat + (b 3936).toNat := by
    apply three_equal ((b 7968).toNat + (b 6048).toNat + (b 5984).toNat) (b 5088) (b 7072) (b 7008) (b 2016) (b 4000) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m4896
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1824
  have t27 : (b 7104).toNat + (b 7072).toNat + (b 7008).toNat = (b 4032).toNat + (b 4000).toNat + (b 3936).toNat := by
    apply three_equal ((b 8064).toNat + (b 8000).toNat + (b 7968).toNat) (b 7104) (b 7072) (b 7008) (b 4032) (b 4000) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6912
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3840
  have link5088 := one_equal (b 5088).toNat (b 7104).toNat (b 7072).toNat (b 7008).toNat (b 2016).toNat (b 4032).toNat (b 4000).toNat (b 3936).toNat t24 t25 t26 t27
  have e5088 := link5088
  have t28 : (b 5600).toNat + (b 7616).toNat + (b 7584).toNat = (b 2016).toNat + (b 4032).toNat + (b 4000).toNat := by
    apply three_equal ((b 8064).toNat + (b 6080).toNat + (b 6048).toNat) (b 5600) (b 7616) (b 7584) (b 2016) (b 4032) (b 4000)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5504
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1920
  have t29 : (b 5600).toNat + (b 7616).toNat + (b 7520).toNat = (b 2016).toNat + (b 4032).toNat + (b 3936).toNat := by
    apply three_equal ((b 8000).toNat + (b 6080).toNat + (b 5984).toNat) (b 5600) (b 7616) (b 7520) (b 2016) (b 4032) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5440
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1856
  have t30 : (b 5600).toNat + (b 7584).toNat + (b 7520).toNat = (b 2016).toNat + (b 4000).toNat + (b 3936).toNat := by
    apply three_equal ((b 7968).toNat + (b 6048).toNat + (b 5984).toNat) (b 5600) (b 7584) (b 7520) (b 2016) (b 4000) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5408
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1824
  have t31 : (b 7616).toNat + (b 7584).toNat + (b 7520).toNat = (b 4032).toNat + (b 4000).toNat + (b 3936).toNat := by
    apply three_equal ((b 8064).toNat + (b 8000).toNat + (b 7968).toNat) (b 7616) (b 7584) (b 7520) (b 4032) (b 4000) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7424
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3840
  have link5600 := one_equal (b 5600).toNat (b 7616).toNat (b 7584).toNat (b 7520).toNat (b 2016).toNat (b 4032).toNat (b 4000).toNat (b 3936).toNat t28 t29 t30 t31
  have e5600 := link5600
  have t32 : (b 5856).toNat + (b 7872).toNat + (b 7840).toNat = (b 2016).toNat + (b 4032).toNat + (b 4000).toNat := by
    apply three_equal ((b 8064).toNat + (b 6080).toNat + (b 6048).toNat) (b 5856) (b 7872) (b 7840) (b 2016) (b 4032) (b 4000)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5760
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1920
  have t33 : (b 5856).toNat + (b 7872).toNat + (b 7776).toNat = (b 2016).toNat + (b 4032).toNat + (b 3936).toNat := by
    apply three_equal ((b 8000).toNat + (b 6080).toNat + (b 5984).toNat) (b 5856) (b 7872) (b 7776) (b 2016) (b 4032) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5696
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1856
  have t34 : (b 5856).toNat + (b 7840).toNat + (b 7776).toNat = (b 2016).toNat + (b 4000).toNat + (b 3936).toNat := by
    apply three_equal ((b 7968).toNat + (b 6048).toNat + (b 5984).toNat) (b 5856) (b 7840) (b 7776) (b 2016) (b 4000) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5664
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1824
  have t35 : (b 7872).toNat + (b 7840).toNat + (b 7776).toNat = (b 4032).toNat + (b 4000).toNat + (b 3936).toNat := by
    apply three_equal ((b 8064).toNat + (b 8000).toNat + (b 7968).toNat) (b 7872) (b 7840) (b 7776) (b 4032) (b 4000) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7680
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3840
  have link5856 := one_equal (b 5856).toNat (b 7872).toNat (b 7840).toNat (b 7776).toNat (b 2016).toNat (b 4032).toNat (b 4000).toNat (b 3936).toNat t32 t33 t34 t35
  have e5856 := link5856
  have t36 : (b 5984).toNat + (b 8000).toNat + (b 7968).toNat = (b 2016).toNat + (b 4032).toNat + (b 4000).toNat := by
    apply three_equal ((b 8064).toNat + (b 6080).toNat + (b 6048).toNat) (b 5984) (b 8000) (b 7968) (b 2016) (b 4032) (b 4000)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5888
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1920
  have t37 : (b 5984).toNat + (b 8000).toNat + (b 7776).toNat = (b 2016).toNat + (b 4032).toNat + (b 3808).toNat := by
    apply three_equal ((b 7872).toNat + (b 6080).toNat + (b 5856).toNat) (b 5984) (b 8000) (b 7776) (b 2016) (b 4032) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5696
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1728
  have t38 : (b 5984).toNat + (b 7968).toNat + (b 7776).toNat = (b 2016).toNat + (b 4000).toNat + (b 3808).toNat := by
    apply three_equal ((b 7840).toNat + (b 6048).toNat + (b 5856).toNat) (b 5984) (b 7968) (b 7776) (b 2016) (b 4000) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5664
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1696
  have t39 : (b 8000).toNat + (b 7968).toNat + (b 7776).toNat = (b 4032).toNat + (b 4000).toNat + (b 3808).toNat := by
    apply three_equal ((b 8064).toNat + (b 7872).toNat + (b 7840).toNat) (b 8000) (b 7968) (b 7776) (b 4032) (b 4000) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7680
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3712
  have link5984 := one_equal (b 5984).toNat (b 8000).toNat (b 7968).toNat (b 7776).toNat (b 2016).toNat (b 4032).toNat (b 4000).toNat (b 3808).toNat t36 t37 t38 t39
  have e5984 := link5984
  have t40 : (b 6048).toNat + (b 8064).toNat + (b 7968).toNat = (b 2016).toNat + (b 4032).toNat + (b 3936).toNat := by
    apply three_equal ((b 8000).toNat + (b 6080).toNat + (b 5984).toNat) (b 6048) (b 8064) (b 7968) (b 2016) (b 4032) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5888
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1856
  have t41 : (b 6048).toNat + (b 8064).toNat + (b 7840).toNat = (b 2016).toNat + (b 4032).toNat + (b 3808).toNat := by
    apply three_equal ((b 7872).toNat + (b 6080).toNat + (b 5856).toNat) (b 6048) (b 8064) (b 7840) (b 2016) (b 4032) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5760
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1728
  have t42 : (b 6048).toNat + (b 7968).toNat + (b 7840).toNat = (b 2016).toNat + (b 3936).toNat + (b 3808).toNat := by
    apply three_equal ((b 7776).toNat + (b 5984).toNat + (b 5856).toNat) (b 6048) (b 7968) (b 7840) (b 2016) (b 3936) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5664
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1632
  have t43 : (b 8064).toNat + (b 7968).toNat + (b 7840).toNat = (b 4032).toNat + (b 3936).toNat + (b 3808).toNat := by
    apply three_equal ((b 8000).toNat + (b 7872).toNat + (b 7776).toNat) (b 8064) (b 7968) (b 7840) (b 4032) (b 3936) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7680
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3648
  have link6048 := one_equal (b 6048).toNat (b 8064).toNat (b 7968).toNat (b 7840).toNat (b 2016).toNat (b 4032).toNat (b 3936).toNat (b 3808).toNat t40 t41 t42 t43
  have e6048 := link6048
  have t44 : (b 6080).toNat + (b 8064).toNat + (b 8000).toNat = (b 2016).toNat + (b 4000).toNat + (b 3936).toNat := by
    apply three_equal ((b 7968).toNat + (b 6048).toNat + (b 5984).toNat) (b 6080) (b 8064) (b 8000) (b 2016) (b 4000) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5888
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1824
  have t45 : (b 6080).toNat + (b 8064).toNat + (b 7872).toNat = (b 2016).toNat + (b 4000).toNat + (b 3808).toNat := by
    apply three_equal ((b 7840).toNat + (b 6048).toNat + (b 5856).toNat) (b 6080) (b 8064) (b 7872) (b 2016) (b 4000) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5760
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1696
  have t46 : (b 6080).toNat + (b 8000).toNat + (b 7872).toNat = (b 2016).toNat + (b 3936).toNat + (b 3808).toNat := by
    apply three_equal ((b 7776).toNat + (b 5984).toNat + (b 5856).toNat) (b 6080) (b 8000) (b 7872) (b 2016) (b 3936) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m5696
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m1632
  have t47 : (b 8064).toNat + (b 8000).toNat + (b 7872).toNat = (b 4000).toNat + (b 3936).toNat + (b 3808).toNat := by
    apply three_equal ((b 7968).toNat + (b 7840).toNat + (b 7776).toNat) (b 8064) (b 8000) (b 7872) (b 4000) (b 3936) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7680
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3616
  have link6080 := one_equal (b 6080).toNat (b 8064).toNat (b 8000).toNat (b 7872).toNat (b 2016).toNat (b 4000).toNat (b 3936).toNat (b 3808).toNat t44 t45 t46 t47
  have e6080 := link6080
  have t48 : (b 6624).toNat + (b 7616).toNat + (b 7584).toNat = (b 3040).toNat + (b 4032).toNat + (b 4000).toNat := by
    apply three_equal ((b 8064).toNat + (b 7104).toNat + (b 7072).toNat) (b 6624) (b 7616) (b 7584) (b 3040) (b 4032) (b 4000)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6528
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2944
  have t49 : (b 6624).toNat + (b 7616).toNat + (b 7520).toNat = (b 3040).toNat + (b 4032).toNat + (b 3936).toNat := by
    apply three_equal ((b 8000).toNat + (b 7104).toNat + (b 7008).toNat) (b 6624) (b 7616) (b 7520) (b 3040) (b 4032) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6464
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2880
  have t50 : (b 6624).toNat + (b 7584).toNat + (b 7520).toNat = (b 3040).toNat + (b 4000).toNat + (b 3936).toNat := by
    apply three_equal ((b 7968).toNat + (b 7072).toNat + (b 7008).toNat) (b 6624) (b 7584) (b 7520) (b 3040) (b 4000) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6432
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2848
  have link6624 := one_equal (b 6624).toNat (b 7616).toNat (b 7584).toNat (b 7520).toNat (b 3040).toNat (b 4032).toNat (b 4000).toNat (b 3936).toNat t48 t49 t50 t31
  have e6624 := link6624.trans e3040
  have t51 : (b 6880).toNat + (b 7872).toNat + (b 7840).toNat = (b 3040).toNat + (b 4032).toNat + (b 4000).toNat := by
    apply three_equal ((b 8064).toNat + (b 7104).toNat + (b 7072).toNat) (b 6880) (b 7872) (b 7840) (b 3040) (b 4032) (b 4000)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6784
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2944
  have t52 : (b 6880).toNat + (b 7872).toNat + (b 7776).toNat = (b 3040).toNat + (b 4032).toNat + (b 3936).toNat := by
    apply three_equal ((b 8000).toNat + (b 7104).toNat + (b 7008).toNat) (b 6880) (b 7872) (b 7776) (b 3040) (b 4032) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6720
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2880
  have t53 : (b 6880).toNat + (b 7840).toNat + (b 7776).toNat = (b 3040).toNat + (b 4000).toNat + (b 3936).toNat := by
    apply three_equal ((b 7968).toNat + (b 7072).toNat + (b 7008).toNat) (b 6880) (b 7840) (b 7776) (b 3040) (b 4000) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6688
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2848
  have link6880 := one_equal (b 6880).toNat (b 7872).toNat (b 7840).toNat (b 7776).toNat (b 3040).toNat (b 4032).toNat (b 4000).toNat (b 3936).toNat t51 t52 t53 t35
  have e6880 := link6880.trans e3040
  have t54 : (b 7008).toNat + (b 8000).toNat + (b 7968).toNat = (b 3040).toNat + (b 4032).toNat + (b 4000).toNat := by
    apply three_equal ((b 8064).toNat + (b 7104).toNat + (b 7072).toNat) (b 7008) (b 8000) (b 7968) (b 3040) (b 4032) (b 4000)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6912
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2944
  have t55 : (b 7008).toNat + (b 8000).toNat + (b 7776).toNat = (b 3040).toNat + (b 4032).toNat + (b 3808).toNat := by
    apply three_equal ((b 7872).toNat + (b 7104).toNat + (b 6880).toNat) (b 7008) (b 8000) (b 7776) (b 3040) (b 4032) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6720
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2752
  have t56 : (b 7008).toNat + (b 7968).toNat + (b 7776).toNat = (b 3040).toNat + (b 4000).toNat + (b 3808).toNat := by
    apply three_equal ((b 7840).toNat + (b 7072).toNat + (b 6880).toNat) (b 7008) (b 7968) (b 7776) (b 3040) (b 4000) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6688
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2720
  have link7008 := one_equal (b 7008).toNat (b 8000).toNat (b 7968).toNat (b 7776).toNat (b 3040).toNat (b 4032).toNat (b 4000).toNat (b 3808).toNat t54 t55 t56 t39
  have e7008 := link7008.trans e3040
  have t57 : (b 7072).toNat + (b 8064).toNat + (b 7968).toNat = (b 3040).toNat + (b 4032).toNat + (b 3936).toNat := by
    apply three_equal ((b 8000).toNat + (b 7104).toNat + (b 7008).toNat) (b 7072) (b 8064) (b 7968) (b 3040) (b 4032) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6912
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2880
  have t58 : (b 7072).toNat + (b 8064).toNat + (b 7840).toNat = (b 3040).toNat + (b 4032).toNat + (b 3808).toNat := by
    apply three_equal ((b 7872).toNat + (b 7104).toNat + (b 6880).toNat) (b 7072) (b 8064) (b 7840) (b 3040) (b 4032) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6784
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2752
  have t59 : (b 7072).toNat + (b 7968).toNat + (b 7840).toNat = (b 3040).toNat + (b 3936).toNat + (b 3808).toNat := by
    apply three_equal ((b 7776).toNat + (b 7008).toNat + (b 6880).toNat) (b 7072) (b 7968) (b 7840) (b 3040) (b 3936) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6688
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2656
  have link7072 := one_equal (b 7072).toNat (b 8064).toNat (b 7968).toNat (b 7840).toNat (b 3040).toNat (b 4032).toNat (b 3936).toNat (b 3808).toNat t57 t58 t59 t43
  have e7072 := link7072.trans e3040
  have t60 : (b 7104).toNat + (b 8064).toNat + (b 8000).toNat = (b 3040).toNat + (b 4000).toNat + (b 3936).toNat := by
    apply three_equal ((b 7968).toNat + (b 7072).toNat + (b 7008).toNat) (b 7104) (b 8064) (b 8000) (b 3040) (b 4000) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6912
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2848
  have t61 : (b 7104).toNat + (b 8064).toNat + (b 7872).toNat = (b 3040).toNat + (b 4000).toNat + (b 3808).toNat := by
    apply three_equal ((b 7840).toNat + (b 7072).toNat + (b 6880).toNat) (b 7104) (b 8064) (b 7872) (b 3040) (b 4000) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6784
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2720
  have t62 : (b 7104).toNat + (b 8000).toNat + (b 7872).toNat = (b 3040).toNat + (b 3936).toNat + (b 3808).toNat := by
    apply three_equal ((b 7776).toNat + (b 7008).toNat + (b 6880).toNat) (b 7104) (b 8000) (b 7872) (b 3040) (b 3936) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m6720
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m2656
  have link7104 := one_equal (b 7104).toNat (b 8064).toNat (b 8000).toNat (b 7872).toNat (b 3040).toNat (b 4000).toNat (b 3936).toNat (b 3808).toNat t60 t61 t62 t47
  have e7104 := link7104.trans e3040
  have t63 : (b 7392).toNat + (b 7872).toNat + (b 7840).toNat = (b 3552).toNat + (b 4032).toNat + (b 4000).toNat := by
    apply three_equal ((b 8064).toNat + (b 7616).toNat + (b 7584).toNat) (b 7392) (b 7872) (b 7840) (b 3552) (b 4032) (b 4000)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7296
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3456
  have t64 : (b 7392).toNat + (b 7872).toNat + (b 7776).toNat = (b 3552).toNat + (b 4032).toNat + (b 3936).toNat := by
    apply three_equal ((b 8000).toNat + (b 7616).toNat + (b 7520).toNat) (b 7392) (b 7872) (b 7776) (b 3552) (b 4032) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7232
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3392
  have t65 : (b 7392).toNat + (b 7840).toNat + (b 7776).toNat = (b 3552).toNat + (b 4000).toNat + (b 3936).toNat := by
    apply three_equal ((b 7968).toNat + (b 7584).toNat + (b 7520).toNat) (b 7392) (b 7840) (b 7776) (b 3552) (b 4000) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7200
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3360
  have link7392 := one_equal (b 7392).toNat (b 7872).toNat (b 7840).toNat (b 7776).toNat (b 3552).toNat (b 4032).toNat (b 4000).toNat (b 3936).toNat t63 t64 t65 t35
  have e7392 := link7392.trans e3552
  have t66 : (b 7520).toNat + (b 8000).toNat + (b 7968).toNat = (b 3552).toNat + (b 4032).toNat + (b 4000).toNat := by
    apply three_equal ((b 8064).toNat + (b 7616).toNat + (b 7584).toNat) (b 7520) (b 8000) (b 7968) (b 3552) (b 4032) (b 4000)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7424
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3456
  have t67 : (b 7520).toNat + (b 8000).toNat + (b 7776).toNat = (b 3552).toNat + (b 4032).toNat + (b 3808).toNat := by
    apply three_equal ((b 7872).toNat + (b 7616).toNat + (b 7392).toNat) (b 7520) (b 8000) (b 7776) (b 3552) (b 4032) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7232
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3264
  have t68 : (b 7520).toNat + (b 7968).toNat + (b 7776).toNat = (b 3552).toNat + (b 4000).toNat + (b 3808).toNat := by
    apply three_equal ((b 7840).toNat + (b 7584).toNat + (b 7392).toNat) (b 7520) (b 7968) (b 7776) (b 3552) (b 4000) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7200
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3232
  have link7520 := one_equal (b 7520).toNat (b 8000).toNat (b 7968).toNat (b 7776).toNat (b 3552).toNat (b 4032).toNat (b 4000).toNat (b 3808).toNat t66 t67 t68 t39
  have e7520 := link7520.trans e3552
  have t69 : (b 7584).toNat + (b 8064).toNat + (b 7968).toNat = (b 3552).toNat + (b 4032).toNat + (b 3936).toNat := by
    apply three_equal ((b 8000).toNat + (b 7616).toNat + (b 7520).toNat) (b 7584) (b 8064) (b 7968) (b 3552) (b 4032) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7424
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3392
  have t70 : (b 7584).toNat + (b 8064).toNat + (b 7840).toNat = (b 3552).toNat + (b 4032).toNat + (b 3808).toNat := by
    apply three_equal ((b 7872).toNat + (b 7616).toNat + (b 7392).toNat) (b 7584) (b 8064) (b 7840) (b 3552) (b 4032) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7296
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3264
  have t71 : (b 7584).toNat + (b 7968).toNat + (b 7840).toNat = (b 3552).toNat + (b 3936).toNat + (b 3808).toNat := by
    apply three_equal ((b 7776).toNat + (b 7520).toNat + (b 7392).toNat) (b 7584) (b 7968) (b 7840) (b 3552) (b 3936) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7200
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3168
  have link7584 := one_equal (b 7584).toNat (b 8064).toNat (b 7968).toNat (b 7840).toNat (b 3552).toNat (b 4032).toNat (b 3936).toNat (b 3808).toNat t69 t70 t71 t43
  have e7584 := link7584.trans e3552
  have t72 : (b 7616).toNat + (b 8064).toNat + (b 8000).toNat = (b 3552).toNat + (b 4000).toNat + (b 3936).toNat := by
    apply three_equal ((b 7968).toNat + (b 7584).toNat + (b 7520).toNat) (b 7616) (b 8064) (b 8000) (b 3552) (b 4000) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7424
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3360
  have t73 : (b 7616).toNat + (b 8064).toNat + (b 7872).toNat = (b 3552).toNat + (b 4000).toNat + (b 3808).toNat := by
    apply three_equal ((b 7840).toNat + (b 7584).toNat + (b 7392).toNat) (b 7616) (b 8064) (b 7872) (b 3552) (b 4000) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7296
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3232
  have t74 : (b 7616).toNat + (b 8000).toNat + (b 7872).toNat = (b 3552).toNat + (b 3936).toNat + (b 3808).toNat := by
    apply three_equal ((b 7776).toNat + (b 7520).toNat + (b 7392).toNat) (b 7616) (b 8000) (b 7872) (b 3552) (b 3936) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7232
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3168
  have link7616 := one_equal (b 7616).toNat (b 8064).toNat (b 8000).toNat (b 7872).toNat (b 3552).toNat (b 4000).toNat (b 3936).toNat (b 3808).toNat t72 t73 t74 t47
  have e7616 := link7616.trans e3552
  have t75 : (b 7776).toNat + (b 8000).toNat + (b 7968).toNat = (b 3808).toNat + (b 4032).toNat + (b 4000).toNat := by
    apply three_equal ((b 8064).toNat + (b 7872).toNat + (b 7840).toNat) (b 7776) (b 8000) (b 7968) (b 3808) (b 4032) (b 4000)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7680
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3712
  have t76 : (b 7776).toNat + (b 8000).toNat + (b 7520).toNat = (b 3808).toNat + (b 4032).toNat + (b 3552).toNat := by
    apply three_equal ((b 7872).toNat + (b 7616).toNat + (b 7392).toNat) (b 7776) (b 8000) (b 7520) (b 3808) (b 4032) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7232
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3264
  have t77 : (b 7776).toNat + (b 7968).toNat + (b 7520).toNat = (b 3808).toNat + (b 4000).toNat + (b 3552).toNat := by
    apply three_equal ((b 7840).toNat + (b 7584).toNat + (b 7392).toNat) (b 7776) (b 7968) (b 7520) (b 3808) (b 4000) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7200
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3232
  have t78 : (b 8000).toNat + (b 7968).toNat + (b 7520).toNat = (b 4032).toNat + (b 4000).toNat + (b 3552).toNat := by
    apply three_equal ((b 8064).toNat + (b 7616).toNat + (b 7584).toNat) (b 8000) (b 7968) (b 7520) (b 4032) (b 4000) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7424
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3456
  have link7776 := one_equal (b 7776).toNat (b 8000).toNat (b 7968).toNat (b 7520).toNat (b 3808).toNat (b 4032).toNat (b 4000).toNat (b 3552).toNat t75 t76 t77 t78
  have e7776 := link7776.trans e3808
  have t79 : (b 7840).toNat + (b 8064).toNat + (b 7968).toNat = (b 3808).toNat + (b 4032).toNat + (b 3936).toNat := by
    apply three_equal ((b 8000).toNat + (b 7872).toNat + (b 7776).toNat) (b 7840) (b 8064) (b 7968) (b 3808) (b 4032) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7680
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3648
  have t80 : (b 7840).toNat + (b 8064).toNat + (b 7584).toNat = (b 3808).toNat + (b 4032).toNat + (b 3552).toNat := by
    apply three_equal ((b 7872).toNat + (b 7616).toNat + (b 7392).toNat) (b 7840) (b 8064) (b 7584) (b 3808) (b 4032) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7296
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3264
  have t81 : (b 7840).toNat + (b 7968).toNat + (b 7584).toNat = (b 3808).toNat + (b 3936).toNat + (b 3552).toNat := by
    apply three_equal ((b 7776).toNat + (b 7520).toNat + (b 7392).toNat) (b 7840) (b 7968) (b 7584) (b 3808) (b 3936) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7200
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3168
  have t82 : (b 8064).toNat + (b 7968).toNat + (b 7584).toNat = (b 4032).toNat + (b 3936).toNat + (b 3552).toNat := by
    apply three_equal ((b 8000).toNat + (b 7616).toNat + (b 7520).toNat) (b 8064) (b 7968) (b 7584) (b 4032) (b 3936) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7424
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3392
  have link7840 := one_equal (b 7840).toNat (b 8064).toNat (b 7968).toNat (b 7584).toNat (b 3808).toNat (b 4032).toNat (b 3936).toNat (b 3552).toNat t79 t80 t81 t82
  have e7840 := link7840.trans e3808
  have t83 : (b 7872).toNat + (b 8064).toNat + (b 8000).toNat = (b 3808).toNat + (b 4000).toNat + (b 3936).toNat := by
    apply three_equal ((b 7968).toNat + (b 7840).toNat + (b 7776).toNat) (b 7872) (b 8064) (b 8000) (b 3808) (b 4000) (b 3936)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7680
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3616
  have t84 : (b 7872).toNat + (b 8064).toNat + (b 7616).toNat = (b 3808).toNat + (b 4000).toNat + (b 3552).toNat := by
    apply three_equal ((b 7840).toNat + (b 7584).toNat + (b 7392).toNat) (b 7872) (b 8064) (b 7616) (b 3808) (b 4000) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7296
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3232
  have t85 : (b 7872).toNat + (b 8000).toNat + (b 7616).toNat = (b 3808).toNat + (b 3936).toNat + (b 3552).toNat := by
    apply three_equal ((b 7776).toNat + (b 7520).toNat + (b 7392).toNat) (b 7872) (b 8000) (b 7616) (b 3808) (b 3936) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7232
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3168
  have t86 : (b 8064).toNat + (b 8000).toNat + (b 7616).toNat = (b 4000).toNat + (b 3936).toNat + (b 3552).toNat := by
    apply three_equal ((b 7968).toNat + (b 7584).toNat + (b 7520).toNat) (b 8064) (b 8000) (b 7616) (b 4000) (b 3936) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7424
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3360
  have link7872 := one_equal (b 7872).toNat (b 8064).toNat (b 8000).toNat (b 7616).toNat (b 3808).toNat (b 4000).toNat (b 3936).toNat (b 3552).toNat t83 t84 t85 t86
  have e7872 := link7872.trans e3808
  have t87 : (b 7968).toNat + (b 8064).toNat + (b 7840).toNat = (b 3936).toNat + (b 4032).toNat + (b 3808).toNat := by
    apply three_equal ((b 8000).toNat + (b 7872).toNat + (b 7776).toNat) (b 7968) (b 8064) (b 7840) (b 3936) (b 4032) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7680
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3648
  have t88 : (b 7968).toNat + (b 8064).toNat + (b 7584).toNat = (b 3936).toNat + (b 4032).toNat + (b 3552).toNat := by
    apply three_equal ((b 8000).toNat + (b 7616).toNat + (b 7520).toNat) (b 7968) (b 8064) (b 7584) (b 3936) (b 4032) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7424
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3392
  have t89 : (b 7968).toNat + (b 7840).toNat + (b 7584).toNat = (b 3936).toNat + (b 3808).toNat + (b 3552).toNat := by
    apply three_equal ((b 7776).toNat + (b 7520).toNat + (b 7392).toNat) (b 7968) (b 7840) (b 7584) (b 3936) (b 3808) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7200
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3168
  have t90 : (b 8064).toNat + (b 7840).toNat + (b 7584).toNat = (b 4032).toNat + (b 3808).toNat + (b 3552).toNat := by
    apply three_equal ((b 7872).toNat + (b 7616).toNat + (b 7392).toNat) (b 8064) (b 7840) (b 7584) (b 4032) (b 3808) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7296
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3264
  have link7968 := one_equal (b 7968).toNat (b 8064).toNat (b 7840).toNat (b 7584).toNat (b 3936).toNat (b 4032).toNat (b 3808).toNat (b 3552).toNat t87 t88 t89 t90
  have e7968 := link7968.trans e3936
  have t91 : (b 8000).toNat + (b 8064).toNat + (b 7872).toNat = (b 3936).toNat + (b 4000).toNat + (b 3808).toNat := by
    apply three_equal ((b 7968).toNat + (b 7840).toNat + (b 7776).toNat) (b 8000) (b 8064) (b 7872) (b 3936) (b 4000) (b 3808)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7680
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3616
  have t92 : (b 8000).toNat + (b 8064).toNat + (b 7616).toNat = (b 3936).toNat + (b 4000).toNat + (b 3552).toNat := by
    apply three_equal ((b 7968).toNat + (b 7584).toNat + (b 7520).toNat) (b 8000) (b 8064) (b 7616) (b 3936) (b 4000) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7424
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3360
  have t93 : (b 8000).toNat + (b 7872).toNat + (b 7616).toNat = (b 3936).toNat + (b 3808).toNat + (b 3552).toNat := by
    apply three_equal ((b 7776).toNat + (b 7520).toNat + (b 7392).toNat) (b 8000) (b 7872) (b 7616) (b 3936) (b 3808) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7232
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3168
  have t94 : (b 8064).toNat + (b 7872).toNat + (b 7616).toNat = (b 4000).toNat + (b 3808).toNat + (b 3552).toNat := by
    apply three_equal ((b 7840).toNat + (b 7584).toNat + (b 7392).toNat) (b 8064) (b 7872) (b 7616) (b 4000) (b 3808) (b 3552)
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m7296
    · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m3232
  have link8000 := one_equal (b 8000).toNat (b 8064).toNat (b 7872).toNat (b 7616).toNat (b 3936).toNat (b 4000).toNat (b 3808).toNat (b 3552).toNat t91 t92 t93 t94
  have e8000 := link8000.trans e3936
  have link8064 := one_equal (b 8064).toNat (b 8000).toNat (b 7872).toNat (b 7616).toNat (b 4000).toNat (b 3936).toNat (b 3808).toNat (b 3552).toNat t47 t86 t94 t93
  have e8064 := link8064.trans e4000
  have v := m480
  rw [e3040, e3552, e5088, e5600, e6624] at v
  have one := full_of_mod (b 2016) v
  exact ⟨one, e3040.trans one, e3552.trans one, e3808.trans one, e3936.trans one, e4000.trans one, e4032.trans one, e5088.trans one, e5600.trans one, e5856.trans one, e5984.trans one, e6048.trans one, e6080.trans one, e6624.trans one, e6880.trans one, e7008.trans one, e7072.trans one, e7104.trans one, e7392.trans one, e7520.trans one, e7584.trans one, e7616.trans one, e7776.trans one, e7840.trans one, e7872.trans one, e7968.trans one, e8000.trans one, e8064.trans one⟩
end Design13
