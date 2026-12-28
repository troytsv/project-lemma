module

public import Lemma040.APG000
public import Lemma040.APG001
public import Lemma040.APG002
public import Lemma040.APG003
public import Lemma040.APG004
public import Lemma040.APG005
public import Lemma040.APG006
public import Lemma040.APG007
public import Lemma040.APG008
public import Lemma040.APG009
public import Lemma040.APG010
public import Lemma040.APG011
public import Lemma040.APG012
public import Lemma040.APG013
public import Lemma040.APG014
public import Lemma040.APG015
public import Lemma040.APG016
public import Lemma040.APG017
public import Lemma040.APG018
public import Lemma040.APG019
public import Lemma040.APG020
public import Lemma040.APG021
public import Lemma040.APG022
public import Lemma040.APG023
public import Lemma040.APG024
public import Lemma040.APG025
public import Lemma040.APG026
public import Lemma040.APG027
public import Lemma040.APG028
public import Lemma040.APG029
public import Lemma040.APG030
public import Lemma040.APG031
public import Lemma040.APG032
public import Lemma040.APG033
public import Lemma040.APG034
public import Lemma040.APG035
public import Lemma040.APG036
public import Lemma040.APG037
public import Lemma040.APG038
public import Lemma040.APG039
public import Lemma040.APG040
public import Lemma040.APG041
public import Lemma040.APG042
public import Lemma040.APG043
public import Lemma040.APG044
public import Lemma040.APG045
public import Lemma040.APG046
public import Lemma040.APG047
public import Lemma040.APG048
public import Lemma040.APG049
public import Lemma040.APG050
public import Lemma040.APG051
public import Lemma040.APG052
public import Lemma040.APG053
public import Lemma040.APG054
public import Lemma040.APG055
public import Lemma040.APG056
public import Lemma040.APG057
public import Lemma040.APG058
public import Lemma040.APG059
public import Lemma040.APG060
public import Lemma040.APG061
public import Lemma040.APG062
public import Lemma040.APG063
public import Lemma040.APG064
public import Lemma040.APG065
public import Lemma040.APG066
public import Lemma040.APG067
public import Lemma040.APG068
public import Lemma040.APG069
public import Lemma040.APG070
public import Lemma040.APG071
public import Lemma040.APG072
public import Lemma040.APG073
public import Lemma040.APG074
public import Lemma040.APG075
public import Lemma040.APG076
public import Lemma040.APG077
public import Lemma040.APG078
public import Lemma040.APG079
public import Lemma040.APG080
public import Lemma040.APG081
public import Lemma040.APG082
public import Lemma040.APG083
public import Lemma040.APG084
public import Lemma040.APG085
public import Lemma040.APG086
public import Lemma040.APG087
public import Lemma040.APVFirst
public import Lemma040.APV60
public import Lemma040.APV61
public import Lemma040.APV62
public import Lemma040.APV63
public import Lemma040.APV64
public import Lemma040.APV65
public import Lemma040.APV66

@[expose] public section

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
