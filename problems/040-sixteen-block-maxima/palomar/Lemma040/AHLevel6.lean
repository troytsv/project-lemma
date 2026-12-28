module

public import Lemma040.AHPart6x00
public import Lemma040.AHPart6x01
public import Lemma040.AHPart6x02
public import Lemma040.AHPart6x03
public import Lemma040.AHPart6x04
public import Lemma040.AHPart6x05
public import Lemma040.AHPart6x06
public import Lemma040.AHPart6x07
public import Lemma040.AHLevel7

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 12000000

namespace Cov.HighSuffix.All

theorem d6p0 : Ready 6 t6p0 := close d7.tail pass6p0
theorem d6p1 : Ready 6 t6p1 := close d7.tail pass6p1
theorem d6p2 : Ready 6 t6p2 := close d7.tail pass6p2
theorem d6p19 : Ready 6 t6p19 := close d7.tail pass6p19
theorem d6p37 : Ready 6 t6p37 := close d7.tail pass6p37
theorem d6p55 : Ready 6 t6p55 := close d7.tail pass6p55
theorem d6p65 : Ready 6 t6p65 := close d7.tail pass6p65
theorem d6p77 : Ready 6 t6p77 := close d7.tail pass6p77
theorem d6p94 : Ready 6 t6p94 := close d7.tail pass6p94
theorem d6p111 : Ready 6 t6p111 := close d7.tail pass6p111
theorem d6p127 : Ready 6 t6p127 := close d7.tail pass6p127
theorem d6p144 : Ready 6 t6p144 := close d7.tail pass6p144
theorem d6p151 : Ready 6 t6p151 := close d7.tail pass6p151
theorem d6p156 : Ready 6 t6p156 := close d7.tail pass6p156
theorem d6p158 : Ready 6 t6p158 := close d7.tail pass6p158
theorem d6p166 : Ready 6 t6p166 := close d7.tail pass6p166
theorem d6p179 : Ready 6 t6p179 := close d7.tail pass6p179
theorem d6p185 : Ready 6 t6p185 := close d7.tail pass6p185
theorem d6p189 : Ready 6 t6p189 := close d7.tail pass6p189
theorem d6p191 : Ready 6 t6p191 := close d7.tail pass6p191
theorem d6p193 : Ready 6 t6p193 := close d7.tail pass6p193
theorem d6p201 : Ready 6 t6p201 := close d7.tail pass6p201
theorem d6p203 : Ready 6 t6p203 := close d7.tail pass6p203
theorem d6p207 : Ready 6 t6p207 := close d7.tail pass6p207
theorem d6p210 : Ready 6 t6p210 := close d7.tail pass6p210
theorem d6p216 : Ready 6 t6p216 := close d7.tail pass6p216
theorem d6p219 : Ready 6 t6p219 := close d7.tail pass6p219
theorem d6p222 : Ready 6 t6p222 := close d7.tail pass6p222
theorem d6p224 : Ready 6 t6p224 := close d7.tail pass6p224

theorem d6 : Ready 6 t6 :=
  (Ready.join (i := 158) (Ready.join (i := 77) (Ready.join (i := 19) (Ready.join (i := 1) d6p0 (Ready.join (i := 2) d6p1 d6p2)) (Ready.join (i := 55) (Ready.join (i := 37) d6p19 d6p37) (Ready.join (i := 65) d6p55 d6p65))) (Ready.join (i := 127) (Ready.join (i := 94) d6p77 (Ready.join (i := 111) d6p94 d6p111)) (Ready.join (i := 151) (Ready.join (i := 144) d6p127 d6p144) (Ready.join (i := 156) d6p151 d6p156)))) (Ready.join (i := 201) (Ready.join (i := 185) (Ready.join (i := 166) d6p158 (Ready.join (i := 179) d6p166 d6p179)) (Ready.join (i := 191) (Ready.join (i := 189) d6p185 d6p189) (Ready.join (i := 193) d6p191 d6p193))) (Ready.join (i := 216) (Ready.join (i := 207) (Ready.join (i := 203) d6p201 d6p203) (Ready.join (i := 210) d6p207 d6p210)) (Ready.join (i := 222) (Ready.join (i := 219) d6p216 d6p219) (Ready.join (i := 224) d6p222 d6p224)))))

end Cov.HighSuffix.All
