module

public import Dihedral014.Bridge014
public import Dihedral014.Grid014Part000
public import Dihedral014.Grid014Part001
public import Dihedral014.Grid014Part002
public import Dihedral014.Grid014Part003
public import Dihedral014.Grid014Part004
public import Dihedral014.Grid014Part005
public import Dihedral014.Grid014Part006
public import Dihedral014.Grid014Part007
public import Dihedral014.Grid014Part008
public import Dihedral014.Grid014Part009
public import Dihedral014.Grid014Part010
public import Dihedral014.Grid014Part011
public import Dihedral014.Grid014Part012
public import Dihedral014.Grid014Part013
public import Dihedral014.Grid014Part014
public import Dihedral014.Grid014Part015
public import Dihedral014.Grid014Part016
public import Dihedral014.Grid014Part017
public import Dihedral014.Grid014Part018
public import Dihedral014.Grid014Part019
public import Dihedral014.Grid014Part020
public import Dihedral014.Grid014Part021
public import Dihedral014.Grid014Part022
public import Dihedral014.Grid014Part023
public import Dihedral014.Grid014Part024
public import Dihedral014.Grid014Part025
public import Dihedral014.Grid014Part026
public import Dihedral014.Grid014Part027
public import Dihedral014.Grid014Part028
public import Dihedral014.Grid014Part029
public import Dihedral014.Grid014Part030
public import Dihedral014.Grid014Part031
public import Dihedral014.Grid014Part032
public import Dihedral014.Grid014Part033
public import Dihedral014.Grid014Part034
public import Dihedral014.Grid014Part035
public import Dihedral014.Grid014Part036
public import Dihedral014.Grid014Part037
public import Dihedral014.Grid014Part038
public import Dihedral014.Grid014Part039
public import Dihedral014.Grid014Part040
public import Dihedral014.Grid014Part041
public import Dihedral014.Grid014Part042
public import Dihedral014.Grid014Part043
public import Dihedral014.Grid014Part044
public import Dihedral014.Grid014Part045
public import Dihedral014.Grid014Part046
public import Dihedral014.Grid014Part047
public import Dihedral014.Grid014Part048
public import Dihedral014.Grid014Part049
public import Dihedral014.Grid014Part050
public import Dihedral014.Grid014Part051
public import Dihedral014.Grid014Part052
public import Dihedral014.Grid014Part053
public import Dihedral014.Grid014Part054
public import Dihedral014.Grid014Part055
public import Dihedral014.Grid014Part056
public import Dihedral014.Grid014Part057
public import Dihedral014.Grid014Part058
public import Dihedral014.Grid014Part059
public import Dihedral014.Grid014Part060
public import Dihedral014.Grid014Part061
public import Dihedral014.Grid014Part062
public import Dihedral014.Grid014Part063
public import Dihedral014.Grid014Part064
public import Dihedral014.Grid014Part065
public import Dihedral014.Grid014Part066
public import Dihedral014.Grid014Part067
public import Dihedral014.Grid014Part068
public import Dihedral014.Grid014Part069
public import Dihedral014.Grid014Part070
public import Dihedral014.Grid014Part071
public import Dihedral014.Grid014Part072
public import Dihedral014.Grid014Part073
public import Dihedral014.Grid014Part074
public import Dihedral014.Grid014Part075
public import Dihedral014.Grid014Part076
public import Dihedral014.Grid014Part077
public import Dihedral014.Grid014Part078
public import Dihedral014.Grid014Part079
public import Dihedral014.Grid014Part080
public import Dihedral014.Grid014Part081
public import Dihedral014.Grid014Part082
public import Dihedral014.Grid014Part083
public import Dihedral014.Grid014Part084
public import Dihedral014.Grid014Part085
public import Dihedral014.Grid014Part086
public import Dihedral014.Grid014Part087
public import Dihedral014.Grid014Part088
public import Dihedral014.Grid014Part089
public import Dihedral014.Grid014Part090
public import Dihedral014.Grid014Part091
public import Dihedral014.Grid014Part092
public import Dihedral014.Grid014Part093
public import Dihedral014.Grid014Part094
public import Dihedral014.Grid014Part095
public import Dihedral014.Grid014Part096
public import Dihedral014.Grid014Part097
public import Dihedral014.Grid014Part098
public import Dihedral014.Grid014Part099
public import Dihedral014.Grid014Part100
public import Dihedral014.Grid014Part101
public import Dihedral014.Grid014Part102
public import Dihedral014.Grid014Part103
public import Dihedral014.Grid014Part104
public import Dihedral014.Grid014Part105
public import Dihedral014.Grid014Part106
public import Dihedral014.Grid014Part107
public import Dihedral014.Grid014Part108
public import Dihedral014.Grid014Part109
public import Dihedral014.Grid014Part110
public import Dihedral014.Grid014Part111
public import Dihedral014.Grid014Part112
public import Dihedral014.Grid014Part113
public import Dihedral014.Grid014Part114

@[expose] public section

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

end Normalized014
