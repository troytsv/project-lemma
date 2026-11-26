import FiveThirdCheck0
import FiveThirdCheck1
import FiveThirdCheck2
import FiveThirdCheck3
import FiveThirdCheck4
import FiveThirdCheck5
import FiveThirdCheck6
import FiveThirdCheck7
import FiveThirdCheck8
import FiveThirdCheck9
import FiveThirdCheck10
import FiveThirdCheck11
import FiveThirdCheck12
import FiveThirdCheck13
import FiveThirdCheck14
import FiveThirdCheck15
namespace CoverForty.FiveThird
open SixPacking
theorem checked (i : Nat) (hi : i < 3877) :
    (program i).Valid codes 10 terminal actions state i := by
  have tables : ∀ q : Fin 243, ∀ r : Fin 16, let j := q.val*16+r.val
      j < 3877 → (program j).Valid codes 10 terminal actions state j := by
    intro q
    fin_cases q
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4
    · exact checked5
    · exact checked6
    · exact checked7
    · exact checked8
    · exact checked9
    · exact checked10
    · exact checked11
    · exact checked12
    · exact checked13
    · exact checked14
    · exact checked15
    · exact checked16
    · exact checked17
    · exact checked18
    · exact checked19
    · exact checked20
    · exact checked21
    · exact checked22
    · exact checked23
    · exact checked24
    · exact checked25
    · exact checked26
    · exact checked27
    · exact checked28
    · exact checked29
    · exact checked30
    · exact checked31
    · exact checked32
    · exact checked33
    · exact checked34
    · exact checked35
    · exact checked36
    · exact checked37
    · exact checked38
    · exact checked39
    · exact checked40
    · exact checked41
    · exact checked42
    · exact checked43
    · exact checked44
    · exact checked45
    · exact checked46
    · exact checked47
    · exact checked48
    · exact checked49
    · exact checked50
    · exact checked51
    · exact checked52
    · exact checked53
    · exact checked54
    · exact checked55
    · exact checked56
    · exact checked57
    · exact checked58
    · exact checked59
    · exact checked60
    · exact checked61
    · exact checked62
    · exact checked63
    · exact checked64
    · exact checked65
    · exact checked66
    · exact checked67
    · exact checked68
    · exact checked69
    · exact checked70
    · exact checked71
    · exact checked72
    · exact checked73
    · exact checked74
    · exact checked75
    · exact checked76
    · exact checked77
    · exact checked78
    · exact checked79
    · exact checked80
    · exact checked81
    · exact checked82
    · exact checked83
    · exact checked84
    · exact checked85
    · exact checked86
    · exact checked87
    · exact checked88
    · exact checked89
    · exact checked90
    · exact checked91
    · exact checked92
    · exact checked93
    · exact checked94
    · exact checked95
    · exact checked96
    · exact checked97
    · exact checked98
    · exact checked99
    · exact checked100
    · exact checked101
    · exact checked102
    · exact checked103
    · exact checked104
    · exact checked105
    · exact checked106
    · exact checked107
    · exact checked108
    · exact checked109
    · exact checked110
    · exact checked111
    · exact checked112
    · exact checked113
    · exact checked114
    · exact checked115
    · exact checked116
    · exact checked117
    · exact checked118
    · exact checked119
    · exact checked120
    · exact checked121
    · exact checked122
    · exact checked123
    · exact checked124
    · exact checked125
    · exact checked126
    · exact checked127
    · exact checked128
    · exact checked129
    · exact checked130
    · exact checked131
    · exact checked132
    · exact checked133
    · exact checked134
    · exact checked135
    · exact checked136
    · exact checked137
    · exact checked138
    · exact checked139
    · exact checked140
    · exact checked141
    · exact checked142
    · exact checked143
    · exact checked144
    · exact checked145
    · exact checked146
    · exact checked147
    · exact checked148
    · exact checked149
    · exact checked150
    · exact checked151
    · exact checked152
    · exact checked153
    · exact checked154
    · exact checked155
    · exact checked156
    · exact checked157
    · exact checked158
    · exact checked159
    · exact checked160
    · exact checked161
    · exact checked162
    · exact checked163
    · exact checked164
    · exact checked165
    · exact checked166
    · exact checked167
    · exact checked168
    · exact checked169
    · exact checked170
    · exact checked171
    · exact checked172
    · exact checked173
    · exact checked174
    · exact checked175
    · exact checked176
    · exact checked177
    · exact checked178
    · exact checked179
    · exact checked180
    · exact checked181
    · exact checked182
    · exact checked183
    · exact checked184
    · exact checked185
    · exact checked186
    · exact checked187
    · exact checked188
    · exact checked189
    · exact checked190
    · exact checked191
    · exact checked192
    · exact checked193
    · exact checked194
    · exact checked195
    · exact checked196
    · exact checked197
    · exact checked198
    · exact checked199
    · exact checked200
    · exact checked201
    · exact checked202
    · exact checked203
    · exact checked204
    · exact checked205
    · exact checked206
    · exact checked207
    · exact checked208
    · exact checked209
    · exact checked210
    · exact checked211
    · exact checked212
    · exact checked213
    · exact checked214
    · exact checked215
    · exact checked216
    · exact checked217
    · exact checked218
    · exact checked219
    · exact checked220
    · exact checked221
    · exact checked222
    · exact checked223
    · exact checked224
    · exact checked225
    · exact checked226
    · exact checked227
    · exact checked228
    · exact checked229
    · exact checked230
    · exact checked231
    · exact checked232
    · exact checked233
    · exact checked234
    · exact checked235
    · exact checked236
    · exact checked237
    · exact checked238
    · exact checked239
    · exact checked240
    · exact checked241
    · exact checked242
  have eq : i/16*16 + i%16 = i := by omega
  have h := tables ⟨i/16,by omega⟩ ⟨i%16,by omega⟩
  simpa only [eq] using h (eq.symm ▸ hi)
end CoverForty.FiveThird
