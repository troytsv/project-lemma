module

public import Design012.SingleCycle

@[expose] public section

namespace Design13
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem copies2 (x : Nat) : 2*x = x+x := by omega
private theorem copies3 (x : Nat) : 3*x = x+x+x := by omega
private theorem copies4 (x : Nat) : 4*x = x+x+x+x := by omega
private theorem copies5 (x : Nat) : 5*x = x+x+x+x+x := by omega
private theorem copies6 (x : Nat) : 6*x = x+x+x+x+x+x := by omega
theorem eq480 (b : Nat → Bool) (h : row b 480 = 6) :
    5*(b 483).toNat + 5*(b 485).toNat + 5*(b 993).toNat + 5*(b 1505).toNat + (b 2016).toNat + 5*(b 2529).toNat + (b 3040).toNat + (b 3552).toNat + 5*(b 4577).toNat + (b 5088).toNat + (b 5600).toNat + (b 6624).toNat = 6 := by
  have hq : (completions 480).map (representative 4) = [483, 485, 485, 483, 993, 1505, 2529, 4577, 483, 485, 485, 993, 1505, 2529, 4577, 483, 485, 993, 1505, 2529, 4577, 483, 993, 1505, 2529, 4577, 993, 1505, 2529, 4577, 2016, 3040, 5088, 3552, 5600, 6624] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod480 (b : Nat → Bool) (h : row b 480 = 6) :
    ((b 2016).toNat + (b 3040).toNat + (b 3552).toNat + (b 5088).toNat + (b 5600).toNat + (b 6624).toNat) % 5 = 1 := by
  have hh := eq480 b h
  clear h
  omega

theorem eq736 (b : Nat → Bool) (h : row b 736 = 6) :
    5*(b 739).toNat + 5*(b 741).toNat + 5*(b 993).toNat + 5*(b 1761).toNat + (b 2016).toNat + 5*(b 2785).toNat + (b 3040).toNat + (b 3808).toNat + 5*(b 4833).toNat + (b 5088).toNat + (b 5856).toNat + (b 6880).toNat = 6 := by
  have hq : (completions 736).map (representative 4) = [739, 741, 741, 739, 993, 1761, 2785, 4833, 739, 741, 741, 993, 1761, 2785, 4833, 739, 741, 993, 1761, 2785, 4833, 739, 993, 1761, 2785, 4833, 993, 1761, 2785, 4833, 2016, 3040, 5088, 3808, 5856, 6880] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod736 (b : Nat → Bool) (h : row b 736 = 6) :
    ((b 2016).toNat + (b 3040).toNat + (b 3808).toNat + (b 5088).toNat + (b 5856).toNat + (b 6880).toNat) % 5 = 1 := by
  have hh := eq736 b h
  clear h
  omega

theorem eq864 (b : Nat → Bool) (h : row b 864 = 6) :
    5*(b 867).toNat + 5*(b 869).toNat + 5*(b 993).toNat + 5*(b 1889).toNat + (b 2016).toNat + 5*(b 2913).toNat + (b 3040).toNat + (b 3936).toNat + 5*(b 4961).toNat + (b 5088).toNat + (b 5984).toNat + (b 7008).toNat = 6 := by
  have hq : (completions 864).map (representative 4) = [867, 869, 869, 867, 993, 1889, 2913, 4961, 867, 869, 869, 993, 1889, 2913, 4961, 867, 869, 993, 1889, 2913, 4961, 867, 993, 1889, 2913, 4961, 993, 1889, 2913, 4961, 2016, 3040, 5088, 3936, 5984, 7008] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod864 (b : Nat → Bool) (h : row b 864 = 6) :
    ((b 2016).toNat + (b 3040).toNat + (b 3936).toNat + (b 5088).toNat + (b 5984).toNat + (b 7008).toNat) % 5 = 1 := by
  have hh := eq864 b h
  clear h
  omega

theorem eq928 (b : Nat → Bool) (h : row b 928 = 6) :
    5*(b 931).toNat + 5*(b 933).toNat + 5*(b 993).toNat + 5*(b 1953).toNat + (b 2016).toNat + 5*(b 2977).toNat + (b 3040).toNat + (b 4000).toNat + 5*(b 5025).toNat + (b 5088).toNat + (b 6048).toNat + (b 7072).toNat = 6 := by
  have hq : (completions 928).map (representative 4) = [931, 933, 933, 931, 993, 1953, 2977, 5025, 931, 933, 933, 993, 1953, 2977, 5025, 931, 933, 993, 1953, 2977, 5025, 931, 993, 1953, 2977, 5025, 993, 1953, 2977, 5025, 2016, 3040, 5088, 4000, 6048, 7072] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod928 (b : Nat → Bool) (h : row b 928 = 6) :
    ((b 2016).toNat + (b 3040).toNat + (b 4000).toNat + (b 5088).toNat + (b 6048).toNat + (b 7072).toNat) % 5 = 1 := by
  have hh := eq928 b h
  clear h
  omega

theorem eq960 (b : Nat → Bool) (h : row b 960 = 6) :
    5*(b 963).toNat + 5*(b 965).toNat + 5*(b 993).toNat + 5*(b 1985).toNat + (b 2016).toNat + 5*(b 3009).toNat + (b 3040).toNat + (b 4032).toNat + 5*(b 5057).toNat + (b 5088).toNat + (b 6080).toNat + (b 7104).toNat = 6 := by
  have hq : (completions 960).map (representative 4) = [963, 965, 965, 963, 993, 1985, 3009, 5057, 963, 965, 965, 993, 1985, 3009, 5057, 963, 965, 993, 1985, 3009, 5057, 963, 993, 1985, 3009, 5057, 993, 1985, 3009, 5057, 2016, 3040, 5088, 4032, 6080, 7104] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod960 (b : Nat → Bool) (h : row b 960 = 6) :
    ((b 2016).toNat + (b 3040).toNat + (b 4032).toNat + (b 5088).toNat + (b 6080).toNat + (b 7104).toNat) % 5 = 1 := by
  have hh := eq960 b h
  clear h
  omega

theorem eq1248 (b : Nat → Bool) (h : row b 1248 = 6) :
    5*(b 1251).toNat + 5*(b 1253).toNat + 5*(b 1505).toNat + 5*(b 1761).toNat + (b 2016).toNat + 5*(b 3297).toNat + (b 3552).toNat + (b 3808).toNat + 5*(b 5345).toNat + (b 5600).toNat + (b 5856).toNat + (b 7392).toNat = 6 := by
  have hq : (completions 1248).map (representative 4) = [1251, 1253, 1253, 1251, 1505, 1761, 3297, 5345, 1251, 1253, 1253, 1505, 1761, 3297, 5345, 1251, 1253, 1505, 1761, 3297, 5345, 1251, 1505, 1761, 3297, 5345, 1505, 1761, 3297, 5345, 2016, 3552, 5600, 3808, 5856, 7392] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod1248 (b : Nat → Bool) (h : row b 1248 = 6) :
    ((b 2016).toNat + (b 3552).toNat + (b 3808).toNat + (b 5600).toNat + (b 5856).toNat + (b 7392).toNat) % 5 = 1 := by
  have hh := eq1248 b h
  clear h
  omega

theorem eq1376 (b : Nat → Bool) (h : row b 1376 = 6) :
    5*(b 1379).toNat + 5*(b 1381).toNat + 5*(b 1505).toNat + 5*(b 1889).toNat + (b 2016).toNat + 5*(b 3425).toNat + (b 3552).toNat + (b 3936).toNat + 5*(b 5473).toNat + (b 5600).toNat + (b 5984).toNat + (b 7520).toNat = 6 := by
  have hq : (completions 1376).map (representative 4) = [1379, 1381, 1381, 1379, 1505, 1889, 3425, 5473, 1379, 1381, 1381, 1505, 1889, 3425, 5473, 1379, 1381, 1505, 1889, 3425, 5473, 1379, 1505, 1889, 3425, 5473, 1505, 1889, 3425, 5473, 2016, 3552, 5600, 3936, 5984, 7520] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod1376 (b : Nat → Bool) (h : row b 1376 = 6) :
    ((b 2016).toNat + (b 3552).toNat + (b 3936).toNat + (b 5600).toNat + (b 5984).toNat + (b 7520).toNat) % 5 = 1 := by
  have hh := eq1376 b h
  clear h
  omega

theorem eq1440 (b : Nat → Bool) (h : row b 1440 = 6) :
    5*(b 1443).toNat + 5*(b 1445).toNat + 5*(b 1505).toNat + 5*(b 1953).toNat + (b 2016).toNat + 5*(b 3489).toNat + (b 3552).toNat + (b 4000).toNat + 5*(b 5537).toNat + (b 5600).toNat + (b 6048).toNat + (b 7584).toNat = 6 := by
  have hq : (completions 1440).map (representative 4) = [1443, 1445, 1445, 1443, 1505, 1953, 3489, 5537, 1443, 1445, 1445, 1505, 1953, 3489, 5537, 1443, 1445, 1505, 1953, 3489, 5537, 1443, 1505, 1953, 3489, 5537, 1505, 1953, 3489, 5537, 2016, 3552, 5600, 4000, 6048, 7584] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod1440 (b : Nat → Bool) (h : row b 1440 = 6) :
    ((b 2016).toNat + (b 3552).toNat + (b 4000).toNat + (b 5600).toNat + (b 6048).toNat + (b 7584).toNat) % 5 = 1 := by
  have hh := eq1440 b h
  clear h
  omega

theorem eq1472 (b : Nat → Bool) (h : row b 1472 = 6) :
    5*(b 1475).toNat + 5*(b 1477).toNat + 5*(b 1505).toNat + 5*(b 1985).toNat + (b 2016).toNat + 5*(b 3521).toNat + (b 3552).toNat + (b 4032).toNat + 5*(b 5569).toNat + (b 5600).toNat + (b 6080).toNat + (b 7616).toNat = 6 := by
  have hq : (completions 1472).map (representative 4) = [1475, 1477, 1477, 1475, 1505, 1985, 3521, 5569, 1475, 1477, 1477, 1505, 1985, 3521, 5569, 1475, 1477, 1505, 1985, 3521, 5569, 1475, 1505, 1985, 3521, 5569, 1505, 1985, 3521, 5569, 2016, 3552, 5600, 4032, 6080, 7616] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod1472 (b : Nat → Bool) (h : row b 1472 = 6) :
    ((b 2016).toNat + (b 3552).toNat + (b 4032).toNat + (b 5600).toNat + (b 6080).toNat + (b 7616).toNat) % 5 = 1 := by
  have hh := eq1472 b h
  clear h
  omega

theorem eq1632 (b : Nat → Bool) (h : row b 1632 = 6) :
    5*(b 1635).toNat + 5*(b 1637).toNat + 5*(b 1761).toNat + 5*(b 1889).toNat + (b 2016).toNat + 5*(b 3681).toNat + (b 3808).toNat + (b 3936).toNat + 5*(b 5729).toNat + (b 5856).toNat + (b 5984).toNat + (b 7776).toNat = 6 := by
  have hq : (completions 1632).map (representative 4) = [1635, 1637, 1637, 1635, 1761, 1889, 3681, 5729, 1635, 1637, 1637, 1761, 1889, 3681, 5729, 1635, 1637, 1761, 1889, 3681, 5729, 1635, 1761, 1889, 3681, 5729, 1761, 1889, 3681, 5729, 2016, 3808, 5856, 3936, 5984, 7776] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod1632 (b : Nat → Bool) (h : row b 1632 = 6) :
    ((b 2016).toNat + (b 3808).toNat + (b 3936).toNat + (b 5856).toNat + (b 5984).toNat + (b 7776).toNat) % 5 = 1 := by
  have hh := eq1632 b h
  clear h
  omega

theorem eq1696 (b : Nat → Bool) (h : row b 1696 = 6) :
    5*(b 1699).toNat + 5*(b 1701).toNat + 5*(b 1761).toNat + 5*(b 1953).toNat + (b 2016).toNat + 5*(b 3745).toNat + (b 3808).toNat + (b 4000).toNat + 5*(b 5793).toNat + (b 5856).toNat + (b 6048).toNat + (b 7840).toNat = 6 := by
  have hq : (completions 1696).map (representative 4) = [1699, 1701, 1701, 1699, 1761, 1953, 3745, 5793, 1699, 1701, 1701, 1761, 1953, 3745, 5793, 1699, 1701, 1761, 1953, 3745, 5793, 1699, 1761, 1953, 3745, 5793, 1761, 1953, 3745, 5793, 2016, 3808, 5856, 4000, 6048, 7840] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod1696 (b : Nat → Bool) (h : row b 1696 = 6) :
    ((b 2016).toNat + (b 3808).toNat + (b 4000).toNat + (b 5856).toNat + (b 6048).toNat + (b 7840).toNat) % 5 = 1 := by
  have hh := eq1696 b h
  clear h
  omega

theorem eq1728 (b : Nat → Bool) (h : row b 1728 = 6) :
    5*(b 1731).toNat + 5*(b 1733).toNat + 5*(b 1761).toNat + 5*(b 1985).toNat + (b 2016).toNat + 5*(b 3777).toNat + (b 3808).toNat + (b 4032).toNat + 5*(b 5825).toNat + (b 5856).toNat + (b 6080).toNat + (b 7872).toNat = 6 := by
  have hq : (completions 1728).map (representative 4) = [1731, 1733, 1733, 1731, 1761, 1985, 3777, 5825, 1731, 1733, 1733, 1761, 1985, 3777, 5825, 1731, 1733, 1761, 1985, 3777, 5825, 1731, 1761, 1985, 3777, 5825, 1761, 1985, 3777, 5825, 2016, 3808, 5856, 4032, 6080, 7872] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod1728 (b : Nat → Bool) (h : row b 1728 = 6) :
    ((b 2016).toNat + (b 3808).toNat + (b 4032).toNat + (b 5856).toNat + (b 6080).toNat + (b 7872).toNat) % 5 = 1 := by
  have hh := eq1728 b h
  clear h
  omega

theorem eq1824 (b : Nat → Bool) (h : row b 1824 = 6) :
    5*(b 1827).toNat + 5*(b 1829).toNat + 5*(b 1889).toNat + 5*(b 1953).toNat + (b 2016).toNat + 5*(b 3873).toNat + (b 3936).toNat + (b 4000).toNat + 5*(b 5921).toNat + (b 5984).toNat + (b 6048).toNat + (b 7968).toNat = 6 := by
  have hq : (completions 1824).map (representative 4) = [1827, 1829, 1829, 1827, 1889, 1953, 3873, 5921, 1827, 1829, 1829, 1889, 1953, 3873, 5921, 1827, 1829, 1889, 1953, 3873, 5921, 1827, 1889, 1953, 3873, 5921, 1889, 1953, 3873, 5921, 2016, 3936, 5984, 4000, 6048, 7968] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod1824 (b : Nat → Bool) (h : row b 1824 = 6) :
    ((b 2016).toNat + (b 3936).toNat + (b 4000).toNat + (b 5984).toNat + (b 6048).toNat + (b 7968).toNat) % 5 = 1 := by
  have hh := eq1824 b h
  clear h
  omega

theorem eq1856 (b : Nat → Bool) (h : row b 1856 = 6) :
    5*(b 1859).toNat + 5*(b 1861).toNat + 5*(b 1889).toNat + 5*(b 1985).toNat + (b 2016).toNat + 5*(b 3905).toNat + (b 3936).toNat + (b 4032).toNat + 5*(b 5953).toNat + (b 5984).toNat + (b 6080).toNat + (b 8000).toNat = 6 := by
  have hq : (completions 1856).map (representative 4) = [1859, 1861, 1861, 1859, 1889, 1985, 3905, 5953, 1859, 1861, 1861, 1889, 1985, 3905, 5953, 1859, 1861, 1889, 1985, 3905, 5953, 1859, 1889, 1985, 3905, 5953, 1889, 1985, 3905, 5953, 2016, 3936, 5984, 4032, 6080, 8000] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod1856 (b : Nat → Bool) (h : row b 1856 = 6) :
    ((b 2016).toNat + (b 3936).toNat + (b 4032).toNat + (b 5984).toNat + (b 6080).toNat + (b 8000).toNat) % 5 = 1 := by
  have hh := eq1856 b h
  clear h
  omega

theorem eq1920 (b : Nat → Bool) (h : row b 1920 = 6) :
    5*(b 1923).toNat + 5*(b 1925).toNat + 5*(b 1953).toNat + 5*(b 1985).toNat + (b 2016).toNat + 5*(b 3969).toNat + (b 4000).toNat + (b 4032).toNat + 5*(b 6017).toNat + (b 6048).toNat + (b 6080).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 1920).map (representative 4) = [1923, 1925, 1925, 1923, 1953, 1985, 3969, 6017, 1923, 1925, 1925, 1953, 1985, 3969, 6017, 1923, 1925, 1953, 1985, 3969, 6017, 1923, 1953, 1985, 3969, 6017, 1953, 1985, 3969, 6017, 2016, 4000, 6048, 4032, 6080, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod1920 (b : Nat → Bool) (h : row b 1920 = 6) :
    ((b 2016).toNat + (b 4000).toNat + (b 4032).toNat + (b 6048).toNat + (b 6080).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq1920 b h
  clear h
  omega

theorem eq2272 (b : Nat → Bool) (h : row b 2272 = 6) :
    5*(b 2275).toNat + 5*(b 2277).toNat + 5*(b 2529).toNat + 5*(b 2785).toNat + (b 3040).toNat + 5*(b 3297).toNat + (b 3552).toNat + (b 3808).toNat + 5*(b 6369).toNat + (b 6624).toNat + (b 6880).toNat + (b 7392).toNat = 6 := by
  have hq : (completions 2272).map (representative 4) = [2275, 2277, 2277, 2275, 2529, 2785, 3297, 6369, 2275, 2277, 2277, 2529, 2785, 3297, 6369, 2275, 2277, 2529, 2785, 3297, 6369, 2275, 2529, 2785, 3297, 6369, 2529, 2785, 3297, 6369, 3040, 3552, 6624, 3808, 6880, 7392] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod2272 (b : Nat → Bool) (h : row b 2272 = 6) :
    ((b 3040).toNat + (b 3552).toNat + (b 3808).toNat + (b 6624).toNat + (b 6880).toNat + (b 7392).toNat) % 5 = 1 := by
  have hh := eq2272 b h
  clear h
  omega

theorem eq2400 (b : Nat → Bool) (h : row b 2400 = 6) :
    5*(b 2403).toNat + 5*(b 2405).toNat + 5*(b 2529).toNat + 5*(b 2913).toNat + (b 3040).toNat + 5*(b 3425).toNat + (b 3552).toNat + (b 3936).toNat + 5*(b 6497).toNat + (b 6624).toNat + (b 7008).toNat + (b 7520).toNat = 6 := by
  have hq : (completions 2400).map (representative 4) = [2403, 2405, 2405, 2403, 2529, 2913, 3425, 6497, 2403, 2405, 2405, 2529, 2913, 3425, 6497, 2403, 2405, 2529, 2913, 3425, 6497, 2403, 2529, 2913, 3425, 6497, 2529, 2913, 3425, 6497, 3040, 3552, 6624, 3936, 7008, 7520] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod2400 (b : Nat → Bool) (h : row b 2400 = 6) :
    ((b 3040).toNat + (b 3552).toNat + (b 3936).toNat + (b 6624).toNat + (b 7008).toNat + (b 7520).toNat) % 5 = 1 := by
  have hh := eq2400 b h
  clear h
  omega

theorem eq2464 (b : Nat → Bool) (h : row b 2464 = 6) :
    5*(b 2467).toNat + 5*(b 2469).toNat + 5*(b 2529).toNat + 5*(b 2977).toNat + (b 3040).toNat + 5*(b 3489).toNat + (b 3552).toNat + (b 4000).toNat + 5*(b 6561).toNat + (b 6624).toNat + (b 7072).toNat + (b 7584).toNat = 6 := by
  have hq : (completions 2464).map (representative 4) = [2467, 2469, 2469, 2467, 2529, 2977, 3489, 6561, 2467, 2469, 2469, 2529, 2977, 3489, 6561, 2467, 2469, 2529, 2977, 3489, 6561, 2467, 2529, 2977, 3489, 6561, 2529, 2977, 3489, 6561, 3040, 3552, 6624, 4000, 7072, 7584] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod2464 (b : Nat → Bool) (h : row b 2464 = 6) :
    ((b 3040).toNat + (b 3552).toNat + (b 4000).toNat + (b 6624).toNat + (b 7072).toNat + (b 7584).toNat) % 5 = 1 := by
  have hh := eq2464 b h
  clear h
  omega

theorem eq2496 (b : Nat → Bool) (h : row b 2496 = 6) :
    5*(b 2499).toNat + 5*(b 2501).toNat + 5*(b 2529).toNat + 5*(b 3009).toNat + (b 3040).toNat + 5*(b 3521).toNat + (b 3552).toNat + (b 4032).toNat + 5*(b 6593).toNat + (b 6624).toNat + (b 7104).toNat + (b 7616).toNat = 6 := by
  have hq : (completions 2496).map (representative 4) = [2499, 2501, 2501, 2499, 2529, 3009, 3521, 6593, 2499, 2501, 2501, 2529, 3009, 3521, 6593, 2499, 2501, 2529, 3009, 3521, 6593, 2499, 2529, 3009, 3521, 6593, 2529, 3009, 3521, 6593, 3040, 3552, 6624, 4032, 7104, 7616] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod2496 (b : Nat → Bool) (h : row b 2496 = 6) :
    ((b 3040).toNat + (b 3552).toNat + (b 4032).toNat + (b 6624).toNat + (b 7104).toNat + (b 7616).toNat) % 5 = 1 := by
  have hh := eq2496 b h
  clear h
  omega

theorem eq2656 (b : Nat → Bool) (h : row b 2656 = 6) :
    5*(b 2659).toNat + 5*(b 2661).toNat + 5*(b 2785).toNat + 5*(b 2913).toNat + (b 3040).toNat + 5*(b 3681).toNat + (b 3808).toNat + (b 3936).toNat + 5*(b 6753).toNat + (b 6880).toNat + (b 7008).toNat + (b 7776).toNat = 6 := by
  have hq : (completions 2656).map (representative 4) = [2659, 2661, 2661, 2659, 2785, 2913, 3681, 6753, 2659, 2661, 2661, 2785, 2913, 3681, 6753, 2659, 2661, 2785, 2913, 3681, 6753, 2659, 2785, 2913, 3681, 6753, 2785, 2913, 3681, 6753, 3040, 3808, 6880, 3936, 7008, 7776] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod2656 (b : Nat → Bool) (h : row b 2656 = 6) :
    ((b 3040).toNat + (b 3808).toNat + (b 3936).toNat + (b 6880).toNat + (b 7008).toNat + (b 7776).toNat) % 5 = 1 := by
  have hh := eq2656 b h
  clear h
  omega

theorem eq2720 (b : Nat → Bool) (h : row b 2720 = 6) :
    5*(b 2723).toNat + 5*(b 2725).toNat + 5*(b 2785).toNat + 5*(b 2977).toNat + (b 3040).toNat + 5*(b 3745).toNat + (b 3808).toNat + (b 4000).toNat + 5*(b 6817).toNat + (b 6880).toNat + (b 7072).toNat + (b 7840).toNat = 6 := by
  have hq : (completions 2720).map (representative 4) = [2723, 2725, 2725, 2723, 2785, 2977, 3745, 6817, 2723, 2725, 2725, 2785, 2977, 3745, 6817, 2723, 2725, 2785, 2977, 3745, 6817, 2723, 2785, 2977, 3745, 6817, 2785, 2977, 3745, 6817, 3040, 3808, 6880, 4000, 7072, 7840] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod2720 (b : Nat → Bool) (h : row b 2720 = 6) :
    ((b 3040).toNat + (b 3808).toNat + (b 4000).toNat + (b 6880).toNat + (b 7072).toNat + (b 7840).toNat) % 5 = 1 := by
  have hh := eq2720 b h
  clear h
  omega

theorem eq2752 (b : Nat → Bool) (h : row b 2752 = 6) :
    5*(b 2755).toNat + 5*(b 2757).toNat + 5*(b 2785).toNat + 5*(b 3009).toNat + (b 3040).toNat + 5*(b 3777).toNat + (b 3808).toNat + (b 4032).toNat + 5*(b 6849).toNat + (b 6880).toNat + (b 7104).toNat + (b 7872).toNat = 6 := by
  have hq : (completions 2752).map (representative 4) = [2755, 2757, 2757, 2755, 2785, 3009, 3777, 6849, 2755, 2757, 2757, 2785, 3009, 3777, 6849, 2755, 2757, 2785, 3009, 3777, 6849, 2755, 2785, 3009, 3777, 6849, 2785, 3009, 3777, 6849, 3040, 3808, 6880, 4032, 7104, 7872] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod2752 (b : Nat → Bool) (h : row b 2752 = 6) :
    ((b 3040).toNat + (b 3808).toNat + (b 4032).toNat + (b 6880).toNat + (b 7104).toNat + (b 7872).toNat) % 5 = 1 := by
  have hh := eq2752 b h
  clear h
  omega

theorem eq2848 (b : Nat → Bool) (h : row b 2848 = 6) :
    5*(b 2851).toNat + 5*(b 2853).toNat + 5*(b 2913).toNat + 5*(b 2977).toNat + (b 3040).toNat + 5*(b 3873).toNat + (b 3936).toNat + (b 4000).toNat + 5*(b 6945).toNat + (b 7008).toNat + (b 7072).toNat + (b 7968).toNat = 6 := by
  have hq : (completions 2848).map (representative 4) = [2851, 2853, 2853, 2851, 2913, 2977, 3873, 6945, 2851, 2853, 2853, 2913, 2977, 3873, 6945, 2851, 2853, 2913, 2977, 3873, 6945, 2851, 2913, 2977, 3873, 6945, 2913, 2977, 3873, 6945, 3040, 3936, 7008, 4000, 7072, 7968] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod2848 (b : Nat → Bool) (h : row b 2848 = 6) :
    ((b 3040).toNat + (b 3936).toNat + (b 4000).toNat + (b 7008).toNat + (b 7072).toNat + (b 7968).toNat) % 5 = 1 := by
  have hh := eq2848 b h
  clear h
  omega

theorem eq2880 (b : Nat → Bool) (h : row b 2880 = 6) :
    5*(b 2883).toNat + 5*(b 2885).toNat + 5*(b 2913).toNat + 5*(b 3009).toNat + (b 3040).toNat + 5*(b 3905).toNat + (b 3936).toNat + (b 4032).toNat + 5*(b 6977).toNat + (b 7008).toNat + (b 7104).toNat + (b 8000).toNat = 6 := by
  have hq : (completions 2880).map (representative 4) = [2883, 2885, 2885, 2883, 2913, 3009, 3905, 6977, 2883, 2885, 2885, 2913, 3009, 3905, 6977, 2883, 2885, 2913, 3009, 3905, 6977, 2883, 2913, 3009, 3905, 6977, 2913, 3009, 3905, 6977, 3040, 3936, 7008, 4032, 7104, 8000] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod2880 (b : Nat → Bool) (h : row b 2880 = 6) :
    ((b 3040).toNat + (b 3936).toNat + (b 4032).toNat + (b 7008).toNat + (b 7104).toNat + (b 8000).toNat) % 5 = 1 := by
  have hh := eq2880 b h
  clear h
  omega

theorem eq2944 (b : Nat → Bool) (h : row b 2944 = 6) :
    5*(b 2947).toNat + 5*(b 2949).toNat + 5*(b 2977).toNat + 5*(b 3009).toNat + (b 3040).toNat + 5*(b 3969).toNat + (b 4000).toNat + (b 4032).toNat + 5*(b 7041).toNat + (b 7072).toNat + (b 7104).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 2944).map (representative 4) = [2947, 2949, 2949, 2947, 2977, 3009, 3969, 7041, 2947, 2949, 2949, 2977, 3009, 3969, 7041, 2947, 2949, 2977, 3009, 3969, 7041, 2947, 2977, 3009, 3969, 7041, 2977, 3009, 3969, 7041, 3040, 4000, 7072, 4032, 7104, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod2944 (b : Nat → Bool) (h : row b 2944 = 6) :
    ((b 3040).toNat + (b 4000).toNat + (b 4032).toNat + (b 7072).toNat + (b 7104).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq2944 b h
  clear h
  omega

theorem eq3168 (b : Nat → Bool) (h : row b 3168 = 6) :
    5*(b 3171).toNat + 5*(b 3173).toNat + 5*(b 3297).toNat + 5*(b 3425).toNat + (b 3552).toNat + 5*(b 3681).toNat + (b 3808).toNat + (b 3936).toNat + 5*(b 7265).toNat + (b 7392).toNat + (b 7520).toNat + (b 7776).toNat = 6 := by
  have hq : (completions 3168).map (representative 4) = [3171, 3173, 3173, 3171, 3297, 3425, 3681, 7265, 3171, 3173, 3173, 3297, 3425, 3681, 7265, 3171, 3173, 3297, 3425, 3681, 7265, 3171, 3297, 3425, 3681, 7265, 3297, 3425, 3681, 7265, 3552, 3808, 7392, 3936, 7520, 7776] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod3168 (b : Nat → Bool) (h : row b 3168 = 6) :
    ((b 3552).toNat + (b 3808).toNat + (b 3936).toNat + (b 7392).toNat + (b 7520).toNat + (b 7776).toNat) % 5 = 1 := by
  have hh := eq3168 b h
  clear h
  omega

theorem eq3232 (b : Nat → Bool) (h : row b 3232 = 6) :
    5*(b 3235).toNat + 5*(b 3237).toNat + 5*(b 3297).toNat + 5*(b 3489).toNat + (b 3552).toNat + 5*(b 3745).toNat + (b 3808).toNat + (b 4000).toNat + 5*(b 7329).toNat + (b 7392).toNat + (b 7584).toNat + (b 7840).toNat = 6 := by
  have hq : (completions 3232).map (representative 4) = [3235, 3237, 3237, 3235, 3297, 3489, 3745, 7329, 3235, 3237, 3237, 3297, 3489, 3745, 7329, 3235, 3237, 3297, 3489, 3745, 7329, 3235, 3297, 3489, 3745, 7329, 3297, 3489, 3745, 7329, 3552, 3808, 7392, 4000, 7584, 7840] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod3232 (b : Nat → Bool) (h : row b 3232 = 6) :
    ((b 3552).toNat + (b 3808).toNat + (b 4000).toNat + (b 7392).toNat + (b 7584).toNat + (b 7840).toNat) % 5 = 1 := by
  have hh := eq3232 b h
  clear h
  omega

theorem eq3264 (b : Nat → Bool) (h : row b 3264 = 6) :
    5*(b 3267).toNat + 5*(b 3269).toNat + 5*(b 3297).toNat + 5*(b 3521).toNat + (b 3552).toNat + 5*(b 3777).toNat + (b 3808).toNat + (b 4032).toNat + 5*(b 7361).toNat + (b 7392).toNat + (b 7616).toNat + (b 7872).toNat = 6 := by
  have hq : (completions 3264).map (representative 4) = [3267, 3269, 3269, 3267, 3297, 3521, 3777, 7361, 3267, 3269, 3269, 3297, 3521, 3777, 7361, 3267, 3269, 3297, 3521, 3777, 7361, 3267, 3297, 3521, 3777, 7361, 3297, 3521, 3777, 7361, 3552, 3808, 7392, 4032, 7616, 7872] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod3264 (b : Nat → Bool) (h : row b 3264 = 6) :
    ((b 3552).toNat + (b 3808).toNat + (b 4032).toNat + (b 7392).toNat + (b 7616).toNat + (b 7872).toNat) % 5 = 1 := by
  have hh := eq3264 b h
  clear h
  omega

theorem eq3360 (b : Nat → Bool) (h : row b 3360 = 6) :
    5*(b 3363).toNat + 5*(b 3365).toNat + 5*(b 3425).toNat + 5*(b 3489).toNat + (b 3552).toNat + 5*(b 3873).toNat + (b 3936).toNat + (b 4000).toNat + 5*(b 7457).toNat + (b 7520).toNat + (b 7584).toNat + (b 7968).toNat = 6 := by
  have hq : (completions 3360).map (representative 4) = [3363, 3365, 3365, 3363, 3425, 3489, 3873, 7457, 3363, 3365, 3365, 3425, 3489, 3873, 7457, 3363, 3365, 3425, 3489, 3873, 7457, 3363, 3425, 3489, 3873, 7457, 3425, 3489, 3873, 7457, 3552, 3936, 7520, 4000, 7584, 7968] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod3360 (b : Nat → Bool) (h : row b 3360 = 6) :
    ((b 3552).toNat + (b 3936).toNat + (b 4000).toNat + (b 7520).toNat + (b 7584).toNat + (b 7968).toNat) % 5 = 1 := by
  have hh := eq3360 b h
  clear h
  omega

theorem eq3392 (b : Nat → Bool) (h : row b 3392 = 6) :
    5*(b 3395).toNat + 5*(b 3397).toNat + 5*(b 3425).toNat + 5*(b 3521).toNat + (b 3552).toNat + 5*(b 3905).toNat + (b 3936).toNat + (b 4032).toNat + 5*(b 7489).toNat + (b 7520).toNat + (b 7616).toNat + (b 8000).toNat = 6 := by
  have hq : (completions 3392).map (representative 4) = [3395, 3397, 3397, 3395, 3425, 3521, 3905, 7489, 3395, 3397, 3397, 3425, 3521, 3905, 7489, 3395, 3397, 3425, 3521, 3905, 7489, 3395, 3425, 3521, 3905, 7489, 3425, 3521, 3905, 7489, 3552, 3936, 7520, 4032, 7616, 8000] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod3392 (b : Nat → Bool) (h : row b 3392 = 6) :
    ((b 3552).toNat + (b 3936).toNat + (b 4032).toNat + (b 7520).toNat + (b 7616).toNat + (b 8000).toNat) % 5 = 1 := by
  have hh := eq3392 b h
  clear h
  omega

theorem eq3456 (b : Nat → Bool) (h : row b 3456 = 6) :
    5*(b 3459).toNat + 5*(b 3461).toNat + 5*(b 3489).toNat + 5*(b 3521).toNat + (b 3552).toNat + 5*(b 3969).toNat + (b 4000).toNat + (b 4032).toNat + 5*(b 7553).toNat + (b 7584).toNat + (b 7616).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 3456).map (representative 4) = [3459, 3461, 3461, 3459, 3489, 3521, 3969, 7553, 3459, 3461, 3461, 3489, 3521, 3969, 7553, 3459, 3461, 3489, 3521, 3969, 7553, 3459, 3489, 3521, 3969, 7553, 3489, 3521, 3969, 7553, 3552, 4000, 7584, 4032, 7616, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod3456 (b : Nat → Bool) (h : row b 3456 = 6) :
    ((b 3552).toNat + (b 4000).toNat + (b 4032).toNat + (b 7584).toNat + (b 7616).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq3456 b h
  clear h
  omega

theorem eq3616 (b : Nat → Bool) (h : row b 3616 = 6) :
    5*(b 3619).toNat + 5*(b 3621).toNat + 5*(b 3681).toNat + 5*(b 3745).toNat + (b 3808).toNat + 5*(b 3873).toNat + (b 3936).toNat + (b 4000).toNat + 5*(b 7713).toNat + (b 7776).toNat + (b 7840).toNat + (b 7968).toNat = 6 := by
  have hq : (completions 3616).map (representative 4) = [3619, 3621, 3621, 3619, 3681, 3745, 3873, 7713, 3619, 3621, 3621, 3681, 3745, 3873, 7713, 3619, 3621, 3681, 3745, 3873, 7713, 3619, 3681, 3745, 3873, 7713, 3681, 3745, 3873, 7713, 3808, 3936, 7776, 4000, 7840, 7968] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod3616 (b : Nat → Bool) (h : row b 3616 = 6) :
    ((b 3808).toNat + (b 3936).toNat + (b 4000).toNat + (b 7776).toNat + (b 7840).toNat + (b 7968).toNat) % 5 = 1 := by
  have hh := eq3616 b h
  clear h
  omega

theorem eq3648 (b : Nat → Bool) (h : row b 3648 = 6) :
    5*(b 3651).toNat + 5*(b 3653).toNat + 5*(b 3681).toNat + 5*(b 3777).toNat + (b 3808).toNat + 5*(b 3905).toNat + (b 3936).toNat + (b 4032).toNat + 5*(b 7745).toNat + (b 7776).toNat + (b 7872).toNat + (b 8000).toNat = 6 := by
  have hq : (completions 3648).map (representative 4) = [3651, 3653, 3653, 3651, 3681, 3777, 3905, 7745, 3651, 3653, 3653, 3681, 3777, 3905, 7745, 3651, 3653, 3681, 3777, 3905, 7745, 3651, 3681, 3777, 3905, 7745, 3681, 3777, 3905, 7745, 3808, 3936, 7776, 4032, 7872, 8000] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod3648 (b : Nat → Bool) (h : row b 3648 = 6) :
    ((b 3808).toNat + (b 3936).toNat + (b 4032).toNat + (b 7776).toNat + (b 7872).toNat + (b 8000).toNat) % 5 = 1 := by
  have hh := eq3648 b h
  clear h
  omega

theorem eq3712 (b : Nat → Bool) (h : row b 3712 = 6) :
    5*(b 3715).toNat + 5*(b 3717).toNat + 5*(b 3745).toNat + 5*(b 3777).toNat + (b 3808).toNat + 5*(b 3969).toNat + (b 4000).toNat + (b 4032).toNat + 5*(b 7809).toNat + (b 7840).toNat + (b 7872).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 3712).map (representative 4) = [3715, 3717, 3717, 3715, 3745, 3777, 3969, 7809, 3715, 3717, 3717, 3745, 3777, 3969, 7809, 3715, 3717, 3745, 3777, 3969, 7809, 3715, 3745, 3777, 3969, 7809, 3745, 3777, 3969, 7809, 3808, 4000, 7840, 4032, 7872, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod3712 (b : Nat → Bool) (h : row b 3712 = 6) :
    ((b 3808).toNat + (b 4000).toNat + (b 4032).toNat + (b 7840).toNat + (b 7872).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq3712 b h
  clear h
  omega

theorem eq3840 (b : Nat → Bool) (h : row b 3840 = 6) :
    5*(b 3843).toNat + 5*(b 3845).toNat + 5*(b 3873).toNat + 5*(b 3905).toNat + (b 3936).toNat + 5*(b 3969).toNat + (b 4000).toNat + (b 4032).toNat + 5*(b 7937).toNat + (b 7968).toNat + (b 8000).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 3840).map (representative 4) = [3843, 3845, 3845, 3843, 3873, 3905, 3969, 7937, 3843, 3845, 3845, 3873, 3905, 3969, 7937, 3843, 3845, 3873, 3905, 3969, 7937, 3843, 3873, 3905, 3969, 7937, 3873, 3905, 3969, 7937, 3936, 4000, 7968, 4032, 8000, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod3840 (b : Nat → Bool) (h : row b 3840 = 6) :
    ((b 3936).toNat + (b 4000).toNat + (b 4032).toNat + (b 7968).toNat + (b 8000).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq3840 b h
  clear h
  omega

theorem eq4320 (b : Nat → Bool) (h : row b 4320 = 6) :
    5*(b 4323).toNat + 5*(b 4325).toNat + 5*(b 4577).toNat + 5*(b 4833).toNat + (b 5088).toNat + 5*(b 5345).toNat + (b 5600).toNat + (b 5856).toNat + 5*(b 6369).toNat + (b 6624).toNat + (b 6880).toNat + (b 7392).toNat = 6 := by
  have hq : (completions 4320).map (representative 4) = [4323, 4325, 4325, 4323, 4577, 4833, 5345, 6369, 4323, 4325, 4325, 4577, 4833, 5345, 6369, 4323, 4325, 4577, 4833, 5345, 6369, 4323, 4577, 4833, 5345, 6369, 4577, 4833, 5345, 6369, 5088, 5600, 6624, 5856, 6880, 7392] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod4320 (b : Nat → Bool) (h : row b 4320 = 6) :
    ((b 5088).toNat + (b 5600).toNat + (b 5856).toNat + (b 6624).toNat + (b 6880).toNat + (b 7392).toNat) % 5 = 1 := by
  have hh := eq4320 b h
  clear h
  omega

theorem eq4448 (b : Nat → Bool) (h : row b 4448 = 6) :
    5*(b 4451).toNat + 5*(b 4453).toNat + 5*(b 4577).toNat + 5*(b 4961).toNat + (b 5088).toNat + 5*(b 5473).toNat + (b 5600).toNat + (b 5984).toNat + 5*(b 6497).toNat + (b 6624).toNat + (b 7008).toNat + (b 7520).toNat = 6 := by
  have hq : (completions 4448).map (representative 4) = [4451, 4453, 4453, 4451, 4577, 4961, 5473, 6497, 4451, 4453, 4453, 4577, 4961, 5473, 6497, 4451, 4453, 4577, 4961, 5473, 6497, 4451, 4577, 4961, 5473, 6497, 4577, 4961, 5473, 6497, 5088, 5600, 6624, 5984, 7008, 7520] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod4448 (b : Nat → Bool) (h : row b 4448 = 6) :
    ((b 5088).toNat + (b 5600).toNat + (b 5984).toNat + (b 6624).toNat + (b 7008).toNat + (b 7520).toNat) % 5 = 1 := by
  have hh := eq4448 b h
  clear h
  omega

theorem eq4512 (b : Nat → Bool) (h : row b 4512 = 6) :
    5*(b 4515).toNat + 5*(b 4517).toNat + 5*(b 4577).toNat + 5*(b 5025).toNat + (b 5088).toNat + 5*(b 5537).toNat + (b 5600).toNat + (b 6048).toNat + 5*(b 6561).toNat + (b 6624).toNat + (b 7072).toNat + (b 7584).toNat = 6 := by
  have hq : (completions 4512).map (representative 4) = [4515, 4517, 4517, 4515, 4577, 5025, 5537, 6561, 4515, 4517, 4517, 4577, 5025, 5537, 6561, 4515, 4517, 4577, 5025, 5537, 6561, 4515, 4577, 5025, 5537, 6561, 4577, 5025, 5537, 6561, 5088, 5600, 6624, 6048, 7072, 7584] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod4512 (b : Nat → Bool) (h : row b 4512 = 6) :
    ((b 5088).toNat + (b 5600).toNat + (b 6048).toNat + (b 6624).toNat + (b 7072).toNat + (b 7584).toNat) % 5 = 1 := by
  have hh := eq4512 b h
  clear h
  omega

theorem eq4544 (b : Nat → Bool) (h : row b 4544 = 6) :
    5*(b 4547).toNat + 5*(b 4549).toNat + 5*(b 4577).toNat + 5*(b 5057).toNat + (b 5088).toNat + 5*(b 5569).toNat + (b 5600).toNat + (b 6080).toNat + 5*(b 6593).toNat + (b 6624).toNat + (b 7104).toNat + (b 7616).toNat = 6 := by
  have hq : (completions 4544).map (representative 4) = [4547, 4549, 4549, 4547, 4577, 5057, 5569, 6593, 4547, 4549, 4549, 4577, 5057, 5569, 6593, 4547, 4549, 4577, 5057, 5569, 6593, 4547, 4577, 5057, 5569, 6593, 4577, 5057, 5569, 6593, 5088, 5600, 6624, 6080, 7104, 7616] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod4544 (b : Nat → Bool) (h : row b 4544 = 6) :
    ((b 5088).toNat + (b 5600).toNat + (b 6080).toNat + (b 6624).toNat + (b 7104).toNat + (b 7616).toNat) % 5 = 1 := by
  have hh := eq4544 b h
  clear h
  omega

theorem eq4704 (b : Nat → Bool) (h : row b 4704 = 6) :
    5*(b 4707).toNat + 5*(b 4709).toNat + 5*(b 4833).toNat + 5*(b 4961).toNat + (b 5088).toNat + 5*(b 5729).toNat + (b 5856).toNat + (b 5984).toNat + 5*(b 6753).toNat + (b 6880).toNat + (b 7008).toNat + (b 7776).toNat = 6 := by
  have hq : (completions 4704).map (representative 4) = [4707, 4709, 4709, 4707, 4833, 4961, 5729, 6753, 4707, 4709, 4709, 4833, 4961, 5729, 6753, 4707, 4709, 4833, 4961, 5729, 6753, 4707, 4833, 4961, 5729, 6753, 4833, 4961, 5729, 6753, 5088, 5856, 6880, 5984, 7008, 7776] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod4704 (b : Nat → Bool) (h : row b 4704 = 6) :
    ((b 5088).toNat + (b 5856).toNat + (b 5984).toNat + (b 6880).toNat + (b 7008).toNat + (b 7776).toNat) % 5 = 1 := by
  have hh := eq4704 b h
  clear h
  omega

theorem eq4768 (b : Nat → Bool) (h : row b 4768 = 6) :
    5*(b 4771).toNat + 5*(b 4773).toNat + 5*(b 4833).toNat + 5*(b 5025).toNat + (b 5088).toNat + 5*(b 5793).toNat + (b 5856).toNat + (b 6048).toNat + 5*(b 6817).toNat + (b 6880).toNat + (b 7072).toNat + (b 7840).toNat = 6 := by
  have hq : (completions 4768).map (representative 4) = [4771, 4773, 4773, 4771, 4833, 5025, 5793, 6817, 4771, 4773, 4773, 4833, 5025, 5793, 6817, 4771, 4773, 4833, 5025, 5793, 6817, 4771, 4833, 5025, 5793, 6817, 4833, 5025, 5793, 6817, 5088, 5856, 6880, 6048, 7072, 7840] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod4768 (b : Nat → Bool) (h : row b 4768 = 6) :
    ((b 5088).toNat + (b 5856).toNat + (b 6048).toNat + (b 6880).toNat + (b 7072).toNat + (b 7840).toNat) % 5 = 1 := by
  have hh := eq4768 b h
  clear h
  omega

theorem eq4800 (b : Nat → Bool) (h : row b 4800 = 6) :
    5*(b 4803).toNat + 5*(b 4805).toNat + 5*(b 4833).toNat + 5*(b 5057).toNat + (b 5088).toNat + 5*(b 5825).toNat + (b 5856).toNat + (b 6080).toNat + 5*(b 6849).toNat + (b 6880).toNat + (b 7104).toNat + (b 7872).toNat = 6 := by
  have hq : (completions 4800).map (representative 4) = [4803, 4805, 4805, 4803, 4833, 5057, 5825, 6849, 4803, 4805, 4805, 4833, 5057, 5825, 6849, 4803, 4805, 4833, 5057, 5825, 6849, 4803, 4833, 5057, 5825, 6849, 4833, 5057, 5825, 6849, 5088, 5856, 6880, 6080, 7104, 7872] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod4800 (b : Nat → Bool) (h : row b 4800 = 6) :
    ((b 5088).toNat + (b 5856).toNat + (b 6080).toNat + (b 6880).toNat + (b 7104).toNat + (b 7872).toNat) % 5 = 1 := by
  have hh := eq4800 b h
  clear h
  omega

theorem eq4896 (b : Nat → Bool) (h : row b 4896 = 6) :
    5*(b 4899).toNat + 5*(b 4901).toNat + 5*(b 4961).toNat + 5*(b 5025).toNat + (b 5088).toNat + 5*(b 5921).toNat + (b 5984).toNat + (b 6048).toNat + 5*(b 6945).toNat + (b 7008).toNat + (b 7072).toNat + (b 7968).toNat = 6 := by
  have hq : (completions 4896).map (representative 4) = [4899, 4901, 4901, 4899, 4961, 5025, 5921, 6945, 4899, 4901, 4901, 4961, 5025, 5921, 6945, 4899, 4901, 4961, 5025, 5921, 6945, 4899, 4961, 5025, 5921, 6945, 4961, 5025, 5921, 6945, 5088, 5984, 7008, 6048, 7072, 7968] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod4896 (b : Nat → Bool) (h : row b 4896 = 6) :
    ((b 5088).toNat + (b 5984).toNat + (b 6048).toNat + (b 7008).toNat + (b 7072).toNat + (b 7968).toNat) % 5 = 1 := by
  have hh := eq4896 b h
  clear h
  omega

theorem eq4928 (b : Nat → Bool) (h : row b 4928 = 6) :
    5*(b 4931).toNat + 5*(b 4933).toNat + 5*(b 4961).toNat + 5*(b 5057).toNat + (b 5088).toNat + 5*(b 5953).toNat + (b 5984).toNat + (b 6080).toNat + 5*(b 6977).toNat + (b 7008).toNat + (b 7104).toNat + (b 8000).toNat = 6 := by
  have hq : (completions 4928).map (representative 4) = [4931, 4933, 4933, 4931, 4961, 5057, 5953, 6977, 4931, 4933, 4933, 4961, 5057, 5953, 6977, 4931, 4933, 4961, 5057, 5953, 6977, 4931, 4961, 5057, 5953, 6977, 4961, 5057, 5953, 6977, 5088, 5984, 7008, 6080, 7104, 8000] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod4928 (b : Nat → Bool) (h : row b 4928 = 6) :
    ((b 5088).toNat + (b 5984).toNat + (b 6080).toNat + (b 7008).toNat + (b 7104).toNat + (b 8000).toNat) % 5 = 1 := by
  have hh := eq4928 b h
  clear h
  omega

theorem eq4992 (b : Nat → Bool) (h : row b 4992 = 6) :
    5*(b 4995).toNat + 5*(b 4997).toNat + 5*(b 5025).toNat + 5*(b 5057).toNat + (b 5088).toNat + 5*(b 6017).toNat + (b 6048).toNat + (b 6080).toNat + 5*(b 7041).toNat + (b 7072).toNat + (b 7104).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 4992).map (representative 4) = [4995, 4997, 4997, 4995, 5025, 5057, 6017, 7041, 4995, 4997, 4997, 5025, 5057, 6017, 7041, 4995, 4997, 5025, 5057, 6017, 7041, 4995, 5025, 5057, 6017, 7041, 5025, 5057, 6017, 7041, 5088, 6048, 7072, 6080, 7104, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod4992 (b : Nat → Bool) (h : row b 4992 = 6) :
    ((b 5088).toNat + (b 6048).toNat + (b 6080).toNat + (b 7072).toNat + (b 7104).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq4992 b h
  clear h
  omega

theorem eq5216 (b : Nat → Bool) (h : row b 5216 = 6) :
    5*(b 5219).toNat + 5*(b 5221).toNat + 5*(b 5345).toNat + 5*(b 5473).toNat + (b 5600).toNat + 5*(b 5729).toNat + (b 5856).toNat + (b 5984).toNat + 5*(b 7265).toNat + (b 7392).toNat + (b 7520).toNat + (b 7776).toNat = 6 := by
  have hq : (completions 5216).map (representative 4) = [5219, 5221, 5221, 5219, 5345, 5473, 5729, 7265, 5219, 5221, 5221, 5345, 5473, 5729, 7265, 5219, 5221, 5345, 5473, 5729, 7265, 5219, 5345, 5473, 5729, 7265, 5345, 5473, 5729, 7265, 5600, 5856, 7392, 5984, 7520, 7776] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod5216 (b : Nat → Bool) (h : row b 5216 = 6) :
    ((b 5600).toNat + (b 5856).toNat + (b 5984).toNat + (b 7392).toNat + (b 7520).toNat + (b 7776).toNat) % 5 = 1 := by
  have hh := eq5216 b h
  clear h
  omega

theorem eq5280 (b : Nat → Bool) (h : row b 5280 = 6) :
    5*(b 5283).toNat + 5*(b 5285).toNat + 5*(b 5345).toNat + 5*(b 5537).toNat + (b 5600).toNat + 5*(b 5793).toNat + (b 5856).toNat + (b 6048).toNat + 5*(b 7329).toNat + (b 7392).toNat + (b 7584).toNat + (b 7840).toNat = 6 := by
  have hq : (completions 5280).map (representative 4) = [5283, 5285, 5285, 5283, 5345, 5537, 5793, 7329, 5283, 5285, 5285, 5345, 5537, 5793, 7329, 5283, 5285, 5345, 5537, 5793, 7329, 5283, 5345, 5537, 5793, 7329, 5345, 5537, 5793, 7329, 5600, 5856, 7392, 6048, 7584, 7840] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod5280 (b : Nat → Bool) (h : row b 5280 = 6) :
    ((b 5600).toNat + (b 5856).toNat + (b 6048).toNat + (b 7392).toNat + (b 7584).toNat + (b 7840).toNat) % 5 = 1 := by
  have hh := eq5280 b h
  clear h
  omega

theorem eq5312 (b : Nat → Bool) (h : row b 5312 = 6) :
    5*(b 5315).toNat + 5*(b 5317).toNat + 5*(b 5345).toNat + 5*(b 5569).toNat + (b 5600).toNat + 5*(b 5825).toNat + (b 5856).toNat + (b 6080).toNat + 5*(b 7361).toNat + (b 7392).toNat + (b 7616).toNat + (b 7872).toNat = 6 := by
  have hq : (completions 5312).map (representative 4) = [5315, 5317, 5317, 5315, 5345, 5569, 5825, 7361, 5315, 5317, 5317, 5345, 5569, 5825, 7361, 5315, 5317, 5345, 5569, 5825, 7361, 5315, 5345, 5569, 5825, 7361, 5345, 5569, 5825, 7361, 5600, 5856, 7392, 6080, 7616, 7872] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod5312 (b : Nat → Bool) (h : row b 5312 = 6) :
    ((b 5600).toNat + (b 5856).toNat + (b 6080).toNat + (b 7392).toNat + (b 7616).toNat + (b 7872).toNat) % 5 = 1 := by
  have hh := eq5312 b h
  clear h
  omega

theorem eq5408 (b : Nat → Bool) (h : row b 5408 = 6) :
    5*(b 5411).toNat + 5*(b 5413).toNat + 5*(b 5473).toNat + 5*(b 5537).toNat + (b 5600).toNat + 5*(b 5921).toNat + (b 5984).toNat + (b 6048).toNat + 5*(b 7457).toNat + (b 7520).toNat + (b 7584).toNat + (b 7968).toNat = 6 := by
  have hq : (completions 5408).map (representative 4) = [5411, 5413, 5413, 5411, 5473, 5537, 5921, 7457, 5411, 5413, 5413, 5473, 5537, 5921, 7457, 5411, 5413, 5473, 5537, 5921, 7457, 5411, 5473, 5537, 5921, 7457, 5473, 5537, 5921, 7457, 5600, 5984, 7520, 6048, 7584, 7968] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod5408 (b : Nat → Bool) (h : row b 5408 = 6) :
    ((b 5600).toNat + (b 5984).toNat + (b 6048).toNat + (b 7520).toNat + (b 7584).toNat + (b 7968).toNat) % 5 = 1 := by
  have hh := eq5408 b h
  clear h
  omega

theorem eq5440 (b : Nat → Bool) (h : row b 5440 = 6) :
    5*(b 5443).toNat + 5*(b 5445).toNat + 5*(b 5473).toNat + 5*(b 5569).toNat + (b 5600).toNat + 5*(b 5953).toNat + (b 5984).toNat + (b 6080).toNat + 5*(b 7489).toNat + (b 7520).toNat + (b 7616).toNat + (b 8000).toNat = 6 := by
  have hq : (completions 5440).map (representative 4) = [5443, 5445, 5445, 5443, 5473, 5569, 5953, 7489, 5443, 5445, 5445, 5473, 5569, 5953, 7489, 5443, 5445, 5473, 5569, 5953, 7489, 5443, 5473, 5569, 5953, 7489, 5473, 5569, 5953, 7489, 5600, 5984, 7520, 6080, 7616, 8000] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod5440 (b : Nat → Bool) (h : row b 5440 = 6) :
    ((b 5600).toNat + (b 5984).toNat + (b 6080).toNat + (b 7520).toNat + (b 7616).toNat + (b 8000).toNat) % 5 = 1 := by
  have hh := eq5440 b h
  clear h
  omega

theorem eq5504 (b : Nat → Bool) (h : row b 5504 = 6) :
    5*(b 5507).toNat + 5*(b 5509).toNat + 5*(b 5537).toNat + 5*(b 5569).toNat + (b 5600).toNat + 5*(b 6017).toNat + (b 6048).toNat + (b 6080).toNat + 5*(b 7553).toNat + (b 7584).toNat + (b 7616).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 5504).map (representative 4) = [5507, 5509, 5509, 5507, 5537, 5569, 6017, 7553, 5507, 5509, 5509, 5537, 5569, 6017, 7553, 5507, 5509, 5537, 5569, 6017, 7553, 5507, 5537, 5569, 6017, 7553, 5537, 5569, 6017, 7553, 5600, 6048, 7584, 6080, 7616, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod5504 (b : Nat → Bool) (h : row b 5504 = 6) :
    ((b 5600).toNat + (b 6048).toNat + (b 6080).toNat + (b 7584).toNat + (b 7616).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq5504 b h
  clear h
  omega

theorem eq5664 (b : Nat → Bool) (h : row b 5664 = 6) :
    5*(b 5667).toNat + 5*(b 5669).toNat + 5*(b 5729).toNat + 5*(b 5793).toNat + (b 5856).toNat + 5*(b 5921).toNat + (b 5984).toNat + (b 6048).toNat + 5*(b 7713).toNat + (b 7776).toNat + (b 7840).toNat + (b 7968).toNat = 6 := by
  have hq : (completions 5664).map (representative 4) = [5667, 5669, 5669, 5667, 5729, 5793, 5921, 7713, 5667, 5669, 5669, 5729, 5793, 5921, 7713, 5667, 5669, 5729, 5793, 5921, 7713, 5667, 5729, 5793, 5921, 7713, 5729, 5793, 5921, 7713, 5856, 5984, 7776, 6048, 7840, 7968] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod5664 (b : Nat → Bool) (h : row b 5664 = 6) :
    ((b 5856).toNat + (b 5984).toNat + (b 6048).toNat + (b 7776).toNat + (b 7840).toNat + (b 7968).toNat) % 5 = 1 := by
  have hh := eq5664 b h
  clear h
  omega

theorem eq5696 (b : Nat → Bool) (h : row b 5696 = 6) :
    5*(b 5699).toNat + 5*(b 5701).toNat + 5*(b 5729).toNat + 5*(b 5825).toNat + (b 5856).toNat + 5*(b 5953).toNat + (b 5984).toNat + (b 6080).toNat + 5*(b 7745).toNat + (b 7776).toNat + (b 7872).toNat + (b 8000).toNat = 6 := by
  have hq : (completions 5696).map (representative 4) = [5699, 5701, 5701, 5699, 5729, 5825, 5953, 7745, 5699, 5701, 5701, 5729, 5825, 5953, 7745, 5699, 5701, 5729, 5825, 5953, 7745, 5699, 5729, 5825, 5953, 7745, 5729, 5825, 5953, 7745, 5856, 5984, 7776, 6080, 7872, 8000] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod5696 (b : Nat → Bool) (h : row b 5696 = 6) :
    ((b 5856).toNat + (b 5984).toNat + (b 6080).toNat + (b 7776).toNat + (b 7872).toNat + (b 8000).toNat) % 5 = 1 := by
  have hh := eq5696 b h
  clear h
  omega

theorem eq5760 (b : Nat → Bool) (h : row b 5760 = 6) :
    5*(b 5763).toNat + 5*(b 5765).toNat + 5*(b 5793).toNat + 5*(b 5825).toNat + (b 5856).toNat + 5*(b 6017).toNat + (b 6048).toNat + (b 6080).toNat + 5*(b 7809).toNat + (b 7840).toNat + (b 7872).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 5760).map (representative 4) = [5763, 5765, 5765, 5763, 5793, 5825, 6017, 7809, 5763, 5765, 5765, 5793, 5825, 6017, 7809, 5763, 5765, 5793, 5825, 6017, 7809, 5763, 5793, 5825, 6017, 7809, 5793, 5825, 6017, 7809, 5856, 6048, 7840, 6080, 7872, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod5760 (b : Nat → Bool) (h : row b 5760 = 6) :
    ((b 5856).toNat + (b 6048).toNat + (b 6080).toNat + (b 7840).toNat + (b 7872).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq5760 b h
  clear h
  omega

theorem eq5888 (b : Nat → Bool) (h : row b 5888 = 6) :
    5*(b 5891).toNat + 5*(b 5893).toNat + 5*(b 5921).toNat + 5*(b 5953).toNat + (b 5984).toNat + 5*(b 6017).toNat + (b 6048).toNat + (b 6080).toNat + 5*(b 7937).toNat + (b 7968).toNat + (b 8000).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 5888).map (representative 4) = [5891, 5893, 5893, 5891, 5921, 5953, 6017, 7937, 5891, 5893, 5893, 5921, 5953, 6017, 7937, 5891, 5893, 5921, 5953, 6017, 7937, 5891, 5921, 5953, 6017, 7937, 5921, 5953, 6017, 7937, 5984, 6048, 7968, 6080, 8000, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod5888 (b : Nat → Bool) (h : row b 5888 = 6) :
    ((b 5984).toNat + (b 6048).toNat + (b 6080).toNat + (b 7968).toNat + (b 8000).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq5888 b h
  clear h
  omega

theorem eq6240 (b : Nat → Bool) (h : row b 6240 = 6) :
    5*(b 6243).toNat + 5*(b 6245).toNat + 5*(b 6369).toNat + 5*(b 6497).toNat + (b 6624).toNat + 5*(b 6753).toNat + (b 6880).toNat + (b 7008).toNat + 5*(b 7265).toNat + (b 7392).toNat + (b 7520).toNat + (b 7776).toNat = 6 := by
  have hq : (completions 6240).map (representative 4) = [6243, 6245, 6245, 6243, 6369, 6497, 6753, 7265, 6243, 6245, 6245, 6369, 6497, 6753, 7265, 6243, 6245, 6369, 6497, 6753, 7265, 6243, 6369, 6497, 6753, 7265, 6369, 6497, 6753, 7265, 6624, 6880, 7392, 7008, 7520, 7776] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod6240 (b : Nat → Bool) (h : row b 6240 = 6) :
    ((b 6624).toNat + (b 6880).toNat + (b 7008).toNat + (b 7392).toNat + (b 7520).toNat + (b 7776).toNat) % 5 = 1 := by
  have hh := eq6240 b h
  clear h
  omega

theorem eq6304 (b : Nat → Bool) (h : row b 6304 = 6) :
    5*(b 6307).toNat + 5*(b 6309).toNat + 5*(b 6369).toNat + 5*(b 6561).toNat + (b 6624).toNat + 5*(b 6817).toNat + (b 6880).toNat + (b 7072).toNat + 5*(b 7329).toNat + (b 7392).toNat + (b 7584).toNat + (b 7840).toNat = 6 := by
  have hq : (completions 6304).map (representative 4) = [6307, 6309, 6309, 6307, 6369, 6561, 6817, 7329, 6307, 6309, 6309, 6369, 6561, 6817, 7329, 6307, 6309, 6369, 6561, 6817, 7329, 6307, 6369, 6561, 6817, 7329, 6369, 6561, 6817, 7329, 6624, 6880, 7392, 7072, 7584, 7840] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod6304 (b : Nat → Bool) (h : row b 6304 = 6) :
    ((b 6624).toNat + (b 6880).toNat + (b 7072).toNat + (b 7392).toNat + (b 7584).toNat + (b 7840).toNat) % 5 = 1 := by
  have hh := eq6304 b h
  clear h
  omega

theorem eq6336 (b : Nat → Bool) (h : row b 6336 = 6) :
    5*(b 6339).toNat + 5*(b 6341).toNat + 5*(b 6369).toNat + 5*(b 6593).toNat + (b 6624).toNat + 5*(b 6849).toNat + (b 6880).toNat + (b 7104).toNat + 5*(b 7361).toNat + (b 7392).toNat + (b 7616).toNat + (b 7872).toNat = 6 := by
  have hq : (completions 6336).map (representative 4) = [6339, 6341, 6341, 6339, 6369, 6593, 6849, 7361, 6339, 6341, 6341, 6369, 6593, 6849, 7361, 6339, 6341, 6369, 6593, 6849, 7361, 6339, 6369, 6593, 6849, 7361, 6369, 6593, 6849, 7361, 6624, 6880, 7392, 7104, 7616, 7872] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod6336 (b : Nat → Bool) (h : row b 6336 = 6) :
    ((b 6624).toNat + (b 6880).toNat + (b 7104).toNat + (b 7392).toNat + (b 7616).toNat + (b 7872).toNat) % 5 = 1 := by
  have hh := eq6336 b h
  clear h
  omega

theorem eq6432 (b : Nat → Bool) (h : row b 6432 = 6) :
    5*(b 6435).toNat + 5*(b 6437).toNat + 5*(b 6497).toNat + 5*(b 6561).toNat + (b 6624).toNat + 5*(b 6945).toNat + (b 7008).toNat + (b 7072).toNat + 5*(b 7457).toNat + (b 7520).toNat + (b 7584).toNat + (b 7968).toNat = 6 := by
  have hq : (completions 6432).map (representative 4) = [6435, 6437, 6437, 6435, 6497, 6561, 6945, 7457, 6435, 6437, 6437, 6497, 6561, 6945, 7457, 6435, 6437, 6497, 6561, 6945, 7457, 6435, 6497, 6561, 6945, 7457, 6497, 6561, 6945, 7457, 6624, 7008, 7520, 7072, 7584, 7968] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod6432 (b : Nat → Bool) (h : row b 6432 = 6) :
    ((b 6624).toNat + (b 7008).toNat + (b 7072).toNat + (b 7520).toNat + (b 7584).toNat + (b 7968).toNat) % 5 = 1 := by
  have hh := eq6432 b h
  clear h
  omega

theorem eq6464 (b : Nat → Bool) (h : row b 6464 = 6) :
    5*(b 6467).toNat + 5*(b 6469).toNat + 5*(b 6497).toNat + 5*(b 6593).toNat + (b 6624).toNat + 5*(b 6977).toNat + (b 7008).toNat + (b 7104).toNat + 5*(b 7489).toNat + (b 7520).toNat + (b 7616).toNat + (b 8000).toNat = 6 := by
  have hq : (completions 6464).map (representative 4) = [6467, 6469, 6469, 6467, 6497, 6593, 6977, 7489, 6467, 6469, 6469, 6497, 6593, 6977, 7489, 6467, 6469, 6497, 6593, 6977, 7489, 6467, 6497, 6593, 6977, 7489, 6497, 6593, 6977, 7489, 6624, 7008, 7520, 7104, 7616, 8000] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod6464 (b : Nat → Bool) (h : row b 6464 = 6) :
    ((b 6624).toNat + (b 7008).toNat + (b 7104).toNat + (b 7520).toNat + (b 7616).toNat + (b 8000).toNat) % 5 = 1 := by
  have hh := eq6464 b h
  clear h
  omega

theorem eq6528 (b : Nat → Bool) (h : row b 6528 = 6) :
    5*(b 6531).toNat + 5*(b 6533).toNat + 5*(b 6561).toNat + 5*(b 6593).toNat + (b 6624).toNat + 5*(b 7041).toNat + (b 7072).toNat + (b 7104).toNat + 5*(b 7553).toNat + (b 7584).toNat + (b 7616).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 6528).map (representative 4) = [6531, 6533, 6533, 6531, 6561, 6593, 7041, 7553, 6531, 6533, 6533, 6561, 6593, 7041, 7553, 6531, 6533, 6561, 6593, 7041, 7553, 6531, 6561, 6593, 7041, 7553, 6561, 6593, 7041, 7553, 6624, 7072, 7584, 7104, 7616, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod6528 (b : Nat → Bool) (h : row b 6528 = 6) :
    ((b 6624).toNat + (b 7072).toNat + (b 7104).toNat + (b 7584).toNat + (b 7616).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq6528 b h
  clear h
  omega

theorem eq6688 (b : Nat → Bool) (h : row b 6688 = 6) :
    5*(b 6691).toNat + 5*(b 6693).toNat + 5*(b 6753).toNat + 5*(b 6817).toNat + (b 6880).toNat + 5*(b 6945).toNat + (b 7008).toNat + (b 7072).toNat + 5*(b 7713).toNat + (b 7776).toNat + (b 7840).toNat + (b 7968).toNat = 6 := by
  have hq : (completions 6688).map (representative 4) = [6691, 6693, 6693, 6691, 6753, 6817, 6945, 7713, 6691, 6693, 6693, 6753, 6817, 6945, 7713, 6691, 6693, 6753, 6817, 6945, 7713, 6691, 6753, 6817, 6945, 7713, 6753, 6817, 6945, 7713, 6880, 7008, 7776, 7072, 7840, 7968] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod6688 (b : Nat → Bool) (h : row b 6688 = 6) :
    ((b 6880).toNat + (b 7008).toNat + (b 7072).toNat + (b 7776).toNat + (b 7840).toNat + (b 7968).toNat) % 5 = 1 := by
  have hh := eq6688 b h
  clear h
  omega

theorem eq6720 (b : Nat → Bool) (h : row b 6720 = 6) :
    5*(b 6723).toNat + 5*(b 6725).toNat + 5*(b 6753).toNat + 5*(b 6849).toNat + (b 6880).toNat + 5*(b 6977).toNat + (b 7008).toNat + (b 7104).toNat + 5*(b 7745).toNat + (b 7776).toNat + (b 7872).toNat + (b 8000).toNat = 6 := by
  have hq : (completions 6720).map (representative 4) = [6723, 6725, 6725, 6723, 6753, 6849, 6977, 7745, 6723, 6725, 6725, 6753, 6849, 6977, 7745, 6723, 6725, 6753, 6849, 6977, 7745, 6723, 6753, 6849, 6977, 7745, 6753, 6849, 6977, 7745, 6880, 7008, 7776, 7104, 7872, 8000] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod6720 (b : Nat → Bool) (h : row b 6720 = 6) :
    ((b 6880).toNat + (b 7008).toNat + (b 7104).toNat + (b 7776).toNat + (b 7872).toNat + (b 8000).toNat) % 5 = 1 := by
  have hh := eq6720 b h
  clear h
  omega

theorem eq6784 (b : Nat → Bool) (h : row b 6784 = 6) :
    5*(b 6787).toNat + 5*(b 6789).toNat + 5*(b 6817).toNat + 5*(b 6849).toNat + (b 6880).toNat + 5*(b 7041).toNat + (b 7072).toNat + (b 7104).toNat + 5*(b 7809).toNat + (b 7840).toNat + (b 7872).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 6784).map (representative 4) = [6787, 6789, 6789, 6787, 6817, 6849, 7041, 7809, 6787, 6789, 6789, 6817, 6849, 7041, 7809, 6787, 6789, 6817, 6849, 7041, 7809, 6787, 6817, 6849, 7041, 7809, 6817, 6849, 7041, 7809, 6880, 7072, 7840, 7104, 7872, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod6784 (b : Nat → Bool) (h : row b 6784 = 6) :
    ((b 6880).toNat + (b 7072).toNat + (b 7104).toNat + (b 7840).toNat + (b 7872).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq6784 b h
  clear h
  omega

theorem eq6912 (b : Nat → Bool) (h : row b 6912 = 6) :
    5*(b 6915).toNat + 5*(b 6917).toNat + 5*(b 6945).toNat + 5*(b 6977).toNat + (b 7008).toNat + 5*(b 7041).toNat + (b 7072).toNat + (b 7104).toNat + 5*(b 7937).toNat + (b 7968).toNat + (b 8000).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 6912).map (representative 4) = [6915, 6917, 6917, 6915, 6945, 6977, 7041, 7937, 6915, 6917, 6917, 6945, 6977, 7041, 7937, 6915, 6917, 6945, 6977, 7041, 7937, 6915, 6945, 6977, 7041, 7937, 6945, 6977, 7041, 7937, 7008, 7072, 7968, 7104, 8000, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod6912 (b : Nat → Bool) (h : row b 6912 = 6) :
    ((b 7008).toNat + (b 7072).toNat + (b 7104).toNat + (b 7968).toNat + (b 8000).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq6912 b h
  clear h
  omega

theorem eq7200 (b : Nat → Bool) (h : row b 7200 = 6) :
    5*(b 7203).toNat + 5*(b 7205).toNat + 5*(b 7265).toNat + 5*(b 7329).toNat + (b 7392).toNat + 5*(b 7457).toNat + (b 7520).toNat + (b 7584).toNat + 5*(b 7713).toNat + (b 7776).toNat + (b 7840).toNat + (b 7968).toNat = 6 := by
  have hq : (completions 7200).map (representative 4) = [7203, 7205, 7205, 7203, 7265, 7329, 7457, 7713, 7203, 7205, 7205, 7265, 7329, 7457, 7713, 7203, 7205, 7265, 7329, 7457, 7713, 7203, 7265, 7329, 7457, 7713, 7265, 7329, 7457, 7713, 7392, 7520, 7776, 7584, 7840, 7968] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod7200 (b : Nat → Bool) (h : row b 7200 = 6) :
    ((b 7392).toNat + (b 7520).toNat + (b 7584).toNat + (b 7776).toNat + (b 7840).toNat + (b 7968).toNat) % 5 = 1 := by
  have hh := eq7200 b h
  clear h
  omega

theorem eq7232 (b : Nat → Bool) (h : row b 7232 = 6) :
    5*(b 7235).toNat + 5*(b 7237).toNat + 5*(b 7265).toNat + 5*(b 7361).toNat + (b 7392).toNat + 5*(b 7489).toNat + (b 7520).toNat + (b 7616).toNat + 5*(b 7745).toNat + (b 7776).toNat + (b 7872).toNat + (b 8000).toNat = 6 := by
  have hq : (completions 7232).map (representative 4) = [7235, 7237, 7237, 7235, 7265, 7361, 7489, 7745, 7235, 7237, 7237, 7265, 7361, 7489, 7745, 7235, 7237, 7265, 7361, 7489, 7745, 7235, 7265, 7361, 7489, 7745, 7265, 7361, 7489, 7745, 7392, 7520, 7776, 7616, 7872, 8000] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod7232 (b : Nat → Bool) (h : row b 7232 = 6) :
    ((b 7392).toNat + (b 7520).toNat + (b 7616).toNat + (b 7776).toNat + (b 7872).toNat + (b 8000).toNat) % 5 = 1 := by
  have hh := eq7232 b h
  clear h
  omega

theorem eq7296 (b : Nat → Bool) (h : row b 7296 = 6) :
    5*(b 7299).toNat + 5*(b 7301).toNat + 5*(b 7329).toNat + 5*(b 7361).toNat + (b 7392).toNat + 5*(b 7553).toNat + (b 7584).toNat + (b 7616).toNat + 5*(b 7809).toNat + (b 7840).toNat + (b 7872).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 7296).map (representative 4) = [7299, 7301, 7301, 7299, 7329, 7361, 7553, 7809, 7299, 7301, 7301, 7329, 7361, 7553, 7809, 7299, 7301, 7329, 7361, 7553, 7809, 7299, 7329, 7361, 7553, 7809, 7329, 7361, 7553, 7809, 7392, 7584, 7840, 7616, 7872, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod7296 (b : Nat → Bool) (h : row b 7296 = 6) :
    ((b 7392).toNat + (b 7584).toNat + (b 7616).toNat + (b 7840).toNat + (b 7872).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq7296 b h
  clear h
  omega

theorem eq7424 (b : Nat → Bool) (h : row b 7424 = 6) :
    5*(b 7427).toNat + 5*(b 7429).toNat + 5*(b 7457).toNat + 5*(b 7489).toNat + (b 7520).toNat + 5*(b 7553).toNat + (b 7584).toNat + (b 7616).toNat + 5*(b 7937).toNat + (b 7968).toNat + (b 8000).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 7424).map (representative 4) = [7427, 7429, 7429, 7427, 7457, 7489, 7553, 7937, 7427, 7429, 7429, 7457, 7489, 7553, 7937, 7427, 7429, 7457, 7489, 7553, 7937, 7427, 7457, 7489, 7553, 7937, 7457, 7489, 7553, 7937, 7520, 7584, 7968, 7616, 8000, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod7424 (b : Nat → Bool) (h : row b 7424 = 6) :
    ((b 7520).toNat + (b 7584).toNat + (b 7616).toNat + (b 7968).toNat + (b 8000).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq7424 b h
  clear h
  omega

theorem eq7680 (b : Nat → Bool) (h : row b 7680 = 6) :
    5*(b 7683).toNat + 5*(b 7685).toNat + 5*(b 7713).toNat + 5*(b 7745).toNat + (b 7776).toNat + 5*(b 7809).toNat + (b 7840).toNat + (b 7872).toNat + 5*(b 7937).toNat + (b 7968).toNat + (b 8000).toNat + (b 8064).toNat = 6 := by
  have hq : (completions 7680).map (representative 4) = [7683, 7685, 7685, 7683, 7713, 7745, 7809, 7937, 7683, 7685, 7685, 7713, 7745, 7809, 7937, 7683, 7685, 7713, 7745, 7809, 7937, 7683, 7713, 7745, 7809, 7937, 7713, 7745, 7809, 7937, 7776, 7840, 7968, 7872, 8000, 8064] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies5]
  ac_rfl

theorem mod7680 (b : Nat → Bool) (h : row b 7680 = 6) :
    ((b 7776).toNat + (b 7840).toNat + (b 7872).toNat + (b 7968).toNat + (b 8000).toNat + (b 8064).toNat) % 5 = 1 := by
  have hh := eq7680 b h
  clear h
  omega

theorem eq225 (b : Nat → Bool) (h : row b 225 = 6) :
    3*(b 231).toNat + 3*(b 235).toNat + 2*(b 483).toNat + 2*(b 485).toNat + 2*(b 739).toNat + 2*(b 741).toNat + (b 993).toNat + 2*(b 1251).toNat + 2*(b 1253).toNat + (b 1505).toNat + (b 1761).toNat + 2*(b 2275).toNat + 2*(b 2277).toNat + (b 2529).toNat + (b 2785).toNat + (b 3297).toNat + 2*(b 4323).toNat + 2*(b 4325).toNat + (b 4577).toNat + (b 4833).toNat + (b 5345).toNat + (b 6369).toNat = 6 := by
  have hq : (completions 225).map (representative 4) = [231, 235, 231, 483, 739, 1251, 2275, 4323, 235, 235, 485, 741, 1253, 2277, 4325, 231, 485, 741, 1253, 2277, 4325, 483, 739, 1251, 2275, 4323, 993, 1505, 2529, 4577, 1761, 2785, 4833, 3297, 5345, 6369] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies2, copies3]
  ac_rfl

theorem eq353 (b : Nat → Bool) (h : row b 353 = 6) :
    3*(b 359).toNat + 3*(b 363).toNat + 2*(b 483).toNat + 2*(b 485).toNat + 2*(b 867).toNat + 2*(b 869).toNat + (b 993).toNat + 2*(b 1379).toNat + 2*(b 1381).toNat + (b 1505).toNat + (b 1889).toNat + 2*(b 2403).toNat + 2*(b 2405).toNat + (b 2529).toNat + (b 2913).toNat + (b 3425).toNat + 2*(b 4451).toNat + 2*(b 4453).toNat + (b 4577).toNat + (b 4961).toNat + (b 5473).toNat + (b 6497).toNat = 6 := by
  have hq : (completions 353).map (representative 4) = [359, 363, 359, 483, 867, 1379, 2403, 4451, 363, 363, 485, 869, 1381, 2405, 4453, 359, 485, 869, 1381, 2405, 4453, 483, 867, 1379, 2403, 4451, 993, 1505, 2529, 4577, 1889, 2913, 4961, 3425, 5473, 6497] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies2, copies3]
  ac_rfl

theorem eq609 (b : Nat → Bool) (h : row b 609 = 6) :
    3*(b 615).toNat + 3*(b 619).toNat + 2*(b 739).toNat + 2*(b 741).toNat + 2*(b 867).toNat + 2*(b 869).toNat + (b 993).toNat + 2*(b 1635).toNat + 2*(b 1637).toNat + (b 1761).toNat + (b 1889).toNat + 2*(b 2659).toNat + 2*(b 2661).toNat + (b 2785).toNat + (b 2913).toNat + (b 3681).toNat + 2*(b 4707).toNat + 2*(b 4709).toNat + (b 4833).toNat + (b 4961).toNat + (b 5729).toNat + (b 6753).toNat = 6 := by
  have hq : (completions 609).map (representative 4) = [615, 619, 615, 739, 867, 1635, 2659, 4707, 619, 619, 741, 869, 1637, 2661, 4709, 615, 741, 869, 1637, 2661, 4709, 739, 867, 1635, 2659, 4707, 993, 1761, 2785, 4833, 1889, 2913, 4961, 3681, 5729, 6753] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies2, copies3]
  ac_rfl

theorem eq99 (b : Nat → Bool) (h : row b 99 = 6) :
    3*(b 111).toNat + 2*(b 231).toNat + (b 235).toNat + 2*(b 359).toNat + (b 363).toNat + (b 483).toNat + 2*(b 615).toNat + (b 619).toNat + (b 739).toNat + (b 867).toNat + 2*(b 1127).toNat + (b 1131).toNat + (b 1251).toNat + (b 1379).toNat + (b 1635).toNat + 2*(b 2151).toNat + (b 2155).toNat + (b 2275).toNat + (b 2403).toNat + (b 2659).toNat + (b 3171).toNat + 2*(b 4199).toNat + (b 4203).toNat + (b 4323).toNat + (b 4451).toNat + (b 4707).toNat + (b 5219).toNat + (b 6243).toNat = 6 := by
  have hq : (completions 99).map (representative 4) = [111, 111, 231, 359, 615, 1127, 2151, 4199, 111, 235, 363, 619, 1131, 2155, 4203, 231, 359, 615, 1127, 2151, 4199, 483, 739, 1251, 2275, 4323, 867, 1379, 2403, 4451, 1635, 2659, 4707, 3171, 5219, 6243] := by decide +kernel
  unfold row at h
  rw [hq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [← h]
  simp only [copies2, copies3]
  ac_rfl

end Design13
