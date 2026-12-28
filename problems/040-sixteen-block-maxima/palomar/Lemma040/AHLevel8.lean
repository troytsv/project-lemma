module

public import Lemma040.AHPart8x00
public import Lemma040.AHPart8x01
public import Lemma040.AHPart8x02
public import Lemma040.AHPart8x03
public import Lemma040.AHPart8x04
public import Lemma040.AHPart8x05
public import Lemma040.AHPart8x06
public import Lemma040.AHPart8x07
public import Lemma040.AHPart8x08
public import Lemma040.AHPart8x09
public import Lemma040.AHLevel9

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 12000000

namespace Cov.HighSuffix.All

theorem d8p676 : Ready 8 t8p676 := close d9.tail pass8p676
theorem d8p679 : Ready 8 t8p679 := close d9.tail pass8p679
theorem d8p691 : Ready 8 t8p691 := close d9.tail pass8p691
theorem d8p709 : Ready 8 t8p709 := close d9.tail pass8p709
theorem d8p725 : Ready 8 t8p725 := close d9.tail pass8p725
theorem d8p743 : Ready 8 t8p743 := close d9.tail pass8p743
theorem d8p760 : Ready 8 t8p760 := close d9.tail pass8p760
theorem d8p777 : Ready 8 t8p777 := close d9.tail pass8p777
theorem d8p793 : Ready 8 t8p793 := close d9.tail pass8p793
theorem d8p809 : Ready 8 t8p809 := close d9.tail pass8p809
theorem d8p825 : Ready 8 t8p825 := close d9.tail pass8p825
theorem d8p841 : Ready 8 t8p841 := close d9.tail pass8p841
theorem d8p857 : Ready 8 t8p857 := close d9.tail pass8p857
theorem d8p873 : Ready 8 t8p873 := close d9.tail pass8p873
theorem d8p890 : Ready 8 t8p890 := close d9.tail pass8p890
theorem d8p907 : Ready 8 t8p907 := close d9.tail pass8p907
theorem d8p924 : Ready 8 t8p924 := close d9.tail pass8p924
theorem d8p941 : Ready 8 t8p941 := close d9.tail pass8p941
theorem d8p957 : Ready 8 t8p957 := close d9.tail pass8p957
theorem d8p973 : Ready 8 t8p973 := close d9.tail pass8p973
theorem d8p990 : Ready 8 t8p990 := close d9.tail pass8p990
theorem d8p1006 : Ready 8 t8p1006 := close d9.tail pass8p1006
theorem d8p1010 : Ready 8 t8p1010 := close d9.tail pass8p1010
theorem d8p1021 : Ready 8 t8p1021 := close d9.tail pass8p1021
theorem d8p1030 : Ready 8 t8p1030 := close d9.tail pass8p1030
theorem d8p1047 : Ready 8 t8p1047 := close d9.tail pass8p1047
theorem d8p1064 : Ready 8 t8p1064 := close d9.tail pass8p1064
theorem d8p1081 : Ready 8 t8p1081 := close d9.tail pass8p1081
theorem d8p1098 : Ready 8 t8p1098 := close d9.tail pass8p1098
theorem d8p1114 : Ready 8 t8p1114 := close d9.tail pass8p1114
theorem d8p1130 : Ready 8 t8p1130 := close d9.tail pass8p1130
theorem d8p1146 : Ready 8 t8p1146 := close d9.tail pass8p1146
theorem d8p1163 : Ready 8 t8p1163 := close d9.tail pass8p1163
theorem d8p1179 : Ready 8 t8p1179 := close d9.tail pass8p1179
theorem d8p1196 : Ready 8 t8p1196 := close d9.tail pass8p1196
theorem d8p1212 : Ready 8 t8p1212 := close d9.tail pass8p1212
theorem d8p1228 : Ready 8 t8p1228 := close d9.tail pass8p1228

theorem d8 : Ready 8 t8 :=
  (Ready.join (i := 957) (Ready.join (i := 809) (Ready.join (i := 725) (Ready.join (i := 691) (Ready.join (i := 679) d8p676 d8p679) (Ready.join (i := 709) d8p691 d8p709)) (Ready.join (i := 760) (Ready.join (i := 743) d8p725 d8p743) (Ready.join (i := 777) d8p760 (Ready.join (i := 793) d8p777 d8p793)))) (Ready.join (i := 873) (Ready.join (i := 841) (Ready.join (i := 825) d8p809 d8p825) (Ready.join (i := 857) d8p841 d8p857)) (Ready.join (i := 907) (Ready.join (i := 890) d8p873 d8p890) (Ready.join (i := 924) d8p907 (Ready.join (i := 941) d8p924 d8p941))))) (Ready.join (i := 1081) (Ready.join (i := 1010) (Ready.join (i := 990) (Ready.join (i := 973) d8p957 d8p973) (Ready.join (i := 1006) d8p990 d8p1006)) (Ready.join (i := 1030) (Ready.join (i := 1021) d8p1010 d8p1021) (Ready.join (i := 1047) d8p1030 (Ready.join (i := 1064) d8p1047 d8p1064)))) (Ready.join (i := 1163) (Ready.join (i := 1114) (Ready.join (i := 1098) d8p1081 d8p1098) (Ready.join (i := 1130) d8p1114 (Ready.join (i := 1146) d8p1130 d8p1146))) (Ready.join (i := 1196) (Ready.join (i := 1179) d8p1163 d8p1179) (Ready.join (i := 1212) d8p1196 (Ready.join (i := 1228) d8p1212 d8p1228))))))

end Cov.HighSuffix.All
