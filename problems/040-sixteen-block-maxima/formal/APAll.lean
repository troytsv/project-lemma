import APG000
import APG001
import APG002
import APG003
import APG004
import APG005
import APG006
import APG007
import APG008
import APG009
import APG010
import APG011
import APG012
import APG013
import APG014
import APG015
import APG016
import APG017
import APG018
import APG019
import APG020
import APG021
import APG022
import APG023
import APG024
import APG025
import APG026
import APG027
import APG028
import APG029
import APG030
import APG031
import APG032
import APG033
import APG034
import APG035
import APG036
import APG037
import APG038
import APG039
import APG040
import APG041
import APG042
import APG043
import APG044
import APG045
import APG046
import APG047
import APG048
import APG049
import APG050
import APG051
import APG052
import APG053
import APG054
import APG055
import APG056
import APG057
import APG058
import APG059
import APG060
import APG061
import APG062
import APG063
import APG064
import APG065
import APG066
import APG067
import APG068
import APG069
import APG070
import APG071
import APG072
import APG073
import APG074
import APG075
import APG076
import APG077
import APG078
import APG079
import APG080
import APG081
import APG082
import APG083
import APG084
import APG085
import APG086
import APG087
import APVFirst
import APV60
import APV61
import APV62
import APV63
import APV64
import APV65
import APV66

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace Cov.PreJoin.All
open Book

theorem out1 : Band t0 t1 0 1 :=
  band000

theorem in1 : Incoming t0 t1 0 1 :=
  incoming1x0

theorem out2 : Band t1 t2 0 1 :=
  band001

theorem in2 : Incoming t1 t2 0 3 :=
  incoming2x0

theorem out3 : Band t2 t3 0 3 :=
  band002

theorem in3 : Incoming t2 t3 0 11 :=
  incoming3x0

theorem out4 : Band t3 t4 0 11 :=
  (splice (splice band003 band004) (splice band005 band006))

theorem in4 : Incoming t3 t4 0 36 :=
  incoming4x0

theorem out5 : Band t4 t5 0 36 :=
  (splice (splice (splice band007 (splice band008 band009)) (splice band010 (splice band011 band012))) (splice (splice band013 (splice band014 band015)) (splice band016 (splice band017 band018))))

theorem in5 : Incoming t4 t5 0 182 :=
  incoming5x0

theorem out6 : Band t5 t6 0 182 :=
  (splice (splice (splice (splice (splice (splice band019 band020) (splice band021 band022)) (splice (splice band023 band024) (splice band025 band026))) (splice (splice (splice band027 band028) (splice band029 band030)) (splice (splice band031 band032) (splice band033 (splice band034 band035))))) (splice (splice (splice (splice band036 band037) (splice band038 band039)) (splice (splice band040 band041) (splice band042 band043))) (splice (splice (splice band044 band045) (splice band046 band047)) (splice (splice band048 band049) (splice band050 (splice band051 band052)))))) (splice (splice (splice (splice (splice band053 band054) (splice band055 band056)) (splice (splice band057 band058) (splice band059 band060))) (splice (splice (splice band061 band062) (splice band063 band064)) (splice (splice band065 band066) (splice band067 (splice band068 band069))))) (splice (splice (splice (splice band070 band071) (splice band072 band073)) (splice (splice band074 band075) (splice band076 (splice band077 band078)))) (splice (splice (splice band079 band080) (splice band081 band082)) (splice (splice band083 band084) (splice band085 (splice band086 band087)))))))

theorem in6 : Incoming t5 t6 0 1225 :=
  (meld (meld incoming6x0 (meld incoming6x192 incoming6x384)) (meld (meld incoming6x576 incoming6x768) (meld incoming6x960 incoming6x1152)))

end Cov.PreJoin.All
