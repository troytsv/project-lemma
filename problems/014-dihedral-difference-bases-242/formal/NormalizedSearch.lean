import Bridge014
import Grid014Part000
import Grid014Part001
import Grid014Part002
import Grid014Part003
import Grid014Part004
import Grid014Part005
import Grid014Part006
import Grid014Part007
import Grid014Part008
import Grid014Part009
import Grid014Part010
import Grid014Part011
import Grid014Part012
import Grid014Part013
import Grid014Part014
import Grid014Part015
import Grid014Part016
import Grid014Part017
import Grid014Part018
import Grid014Part019
import Grid014Part020
import Grid014Part021
import Grid014Part022
import Grid014Part023
import Grid014Part024
import Grid014Part025
import Grid014Part026
import Grid014Part027
import Grid014Part028
import Grid014Part029
import Grid014Part030
import Grid014Part031
import Grid014Part032
import Grid014Part033
import Grid014Part034
import Grid014Part035
import Grid014Part036
import Grid014Part037
import Grid014Part038
import Grid014Part039
import Grid014Part040
import Grid014Part041
import Grid014Part042
import Grid014Part043
import Grid014Part044
import Grid014Part045
import Grid014Part046
import Grid014Part047
import Grid014Part048
import Grid014Part049
import Grid014Part050
import Grid014Part051
import Grid014Part052
import Grid014Part053
import Grid014Part054
import Grid014Part055
import Grid014Part056
import Grid014Part057
import Grid014Part058
import Grid014Part059
import Grid014Part060
import Grid014Part061
import Grid014Part062
import Grid014Part063
import Grid014Part064
import Grid014Part065
import Grid014Part066
import Grid014Part067
import Grid014Part068
import Grid014Part069
import Grid014Part070
import Grid014Part071
import Grid014Part072
import Grid014Part073
import Grid014Part074
import Grid014Part075
import Grid014Part076
import Grid014Part077
import Grid014Part078
import Grid014Part079
import Grid014Part080
import Grid014Part081
import Grid014Part082
import Grid014Part083
import Grid014Part084
import Grid014Part085
import Grid014Part086
import Grid014Part087
import Grid014Part088
import Grid014Part089
import Grid014Part090
import Grid014Part091
import Grid014Part092
import Grid014Part093
import Grid014Part094
import Grid014Part095
import Grid014Part096
import Grid014Part097
import Grid014Part098
import Grid014Part099
import Grid014Part100
import Grid014Part101
import Grid014Part102
import Grid014Part103
import Grid014Part104
import Grid014Part105
import Grid014Part106
import Grid014Part107
import Grid014Part108
import Grid014Part109
import Grid014Part110
import Grid014Part111
import Grid014Part112
import Grid014Part113
import Grid014Part114
namespace Normalized014
theorem normalized_missing (d : Fin 9 → Fin 11) : Missing d := by
  have range00 : Between 0 1024 :=
    (join (join (join grid000 grid001) (join grid002 grid003)) (join (join grid004 grid005) (join grid006 grid007)))
  have range01 : Between 1024 2048 :=
    (join (join (join grid008 grid009) (join grid010 grid011)) (join (join grid012 grid013) (join grid014 grid015)))
  have range02 : Between 2048 3072 :=
    (join (join (join grid016 grid017) (join grid018 grid019)) (join (join grid020 grid021) (join grid022 grid023)))
  have range03 : Between 3072 4096 :=
    (join (join (join grid024 grid025) (join grid026 grid027)) (join (join grid028 grid029) (join grid030 grid031)))
  have range04 : Between 4096 5120 :=
    (join (join (join grid032 grid033) (join grid034 grid035)) (join (join grid036 grid037) (join grid038 grid039)))
  have range05 : Between 5120 6144 :=
    (join (join (join grid040 grid041) (join grid042 grid043)) (join (join grid044 grid045) (join grid046 grid047)))
  have range06 : Between 6144 7168 :=
    (join (join (join grid048 grid049) (join grid050 grid051)) (join (join grid052 grid053) (join grid054 grid055)))
  have range07 : Between 7168 8192 :=
    (join (join (join grid056 grid057) (join grid058 grid059)) (join (join grid060 grid061) (join grid062 grid063)))
  have range08 : Between 8192 9216 :=
    (join (join (join grid064 grid065) (join grid066 grid067)) (join (join grid068 grid069) (join grid070 grid071)))
  have range09 : Between 9216 10240 :=
    (join (join (join grid072 grid073) (join grid074 grid075)) (join (join grid076 grid077) (join grid078 grid079)))
  have range10 : Between 10240 11264 :=
    (join (join (join grid080 grid081) (join grid082 grid083)) (join (join grid084 grid085) (join grid086 grid087)))
  have range11 : Between 11264 12288 :=
    (join (join (join grid088 grid089) (join grid090 grid091)) (join (join grid092 grid093) (join grid094 grid095)))
  have range12 : Between 12288 13312 :=
    (join (join (join grid096 grid097) (join grid098 grid099)) (join (join grid100 grid101) (join grid102 grid103)))
  have range13 : Between 13312 14336 :=
    (join (join (join grid104 grid105) (join grid106 grid107)) (join (join grid108 grid109) (join grid110 grid111)))
  have range14 : Between 14336 14641 :=
    (join grid112 (join grid113 grid114))
  have all : Between 0 14641 :=
    (join (join (join range00 (join range01 range02)) (join (join range03 range04) (join range05 range06))) (join (join (join range07 range08) (join range09 range10)) (join (join range11 range12) (join range13 range14))))
  exact missing_from_audit (fun h hh => all h (Nat.zero_le _) hh) d
#print axioms normalized_missing
end Normalized014
