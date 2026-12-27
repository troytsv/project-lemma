import Eight29Catalog
import Eight29Proof083
import Eight29Proof084
import Eight29Proof085
import Eight29Proof086
import Eight29Proof087
import Eight29Proof088
import Eight29Proof089
import Eight29Proof090
import Eight29Proof091
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cell125 : Region library 125 126 := region (by decide) head125 (chain (chain (partOK run125_0) (partOK run125_1)) (chain (partOK run125_2) (chain (partOK run125_3) (partOK run125_4))))
theorem cell126 : Region library 126 127 := region (by decide) head126 (chain (chain (partOK run126_0) (partOK run126_1)) (chain (partOK run126_2) (chain (partOK run126_3) (partOK run126_4))))
theorem cell127 : Region library 127 128 := region (by decide) head127 (chain (chain (partOK run127_0) (partOK run127_1)) (chain (partOK run127_2) (chain (partOK run127_3) (partOK run127_4))))
theorem cell128 : Region library 128 129 := region (by decide) head128 (chain (chain (partOK run128_0) (partOK run128_1)) (chain (partOK run128_2) (chain (partOK run128_3) (partOK run128_4))))
theorem cell129 : Region library 129 130 := region (by decide) head129 (chain (chain (partOK run129_0) (partOK run129_1)) (chain (partOK run129_2) (chain (partOK run129_3) (partOK run129_4))))
theorem cell130 : Region library 130 131 := region (by decide) head130 (chain (chain (partOK run130_0) (partOK run130_1)) (chain (partOK run130_2) (chain (partOK run130_3) (partOK run130_4))))
theorem cell131 : Region library 131 132 := region (by decide) head131 (chain (chain (partOK run131_0) (partOK run131_1)) (chain (partOK run131_2) (partOK run131_3)))
theorem cell132 : Region library 132 133 := region (by decide) head132 (chain (chain (partOK run132_0) (partOK run132_1)) (chain (partOK run132_2) (partOK run132_3)))
theorem cell133 : Region library 133 134 := region (by decide) head133 (chain (chain (partOK run133_0) (partOK run133_1)) (chain (partOK run133_2) (partOK run133_3)))
theorem cell134 : Region library 134 135 := region (by decide) head134 (chain (partOK run134_0) (chain (partOK run134_1) (partOK run134_2)))
theorem cell135 : Region library 135 136 := region (by decide) head135 (chain (partOK run135_0) (partOK run135_1))
theorem cell136 : Region library 136 137 := region (by decide) head136 (chain (partOK run136_0) (partOK run136_1))
theorem cell137 : Region library 137 138 := region (by decide) head137 (chain (partOK run137_0) (partOK run137_1))
theorem cell138 : Region library 138 139 := region (by decide) head138 (chain (partOK run138_0) (partOK run138_1))
theorem cell139 : Region library 139 140 := region (by decide) head139 (chain (chain (partOK run139_0) (partOK run139_1)) (chain (partOK run139_2) (partOK run139_3)))
theorem cell140 : Region library 140 141 := region (by decide) head140 (chain (partOK run140_0) (partOK run140_1))
theorem cell141 : Region library 141 142 := region (by decide) head141 (chain (chain (partOK run141_0) (partOK run141_1)) (chain (partOK run141_2) (partOK run141_3)))
theorem cell142 : Region library 142 143 := region (by decide) head142 (chain (chain (partOK run142_0) (partOK run142_1)) (chain (partOK run142_2) (partOK run142_3)))
theorem cell143 : Region library 143 144 := region (by decide) head143 (chain (chain (partOK run143_0) (partOK run143_1)) (chain (partOK run143_2) (partOK run143_3)))
theorem cell144 : Region library 144 145 := region (by decide) head144 (chain (chain (partOK run144_0) (partOK run144_1)) (chain (partOK run144_2) (chain (partOK run144_3) (partOK run144_4))))
theorem cell145 : Region library 145 146 := region (by decide) head145 (chain (chain (partOK run145_0) (chain (partOK run145_1) (partOK run145_2))) (chain (partOK run145_3) (chain (partOK run145_4) (partOK run145_5))))
theorem cell146 : Region library 146 147 := region (by decide) head146 (chain (chain (partOK run146_0) (partOK run146_1)) (chain (partOK run146_2) (chain (partOK run146_3) (partOK run146_4))))
theorem cell147 : Region library 147 148 := region (by decide) head147 (chain (partOK run147_0) (chain (partOK run147_1) (partOK run147_2)))
theorem cell148 : Region library 148 149 := region (by decide) head148 (chain (partOK run148_0) (chain (partOK run148_1) (partOK run148_2)))
theorem cell149 : Region library 149 150 := region (by decide) head149 (chain (partOK run149_0) (chain (partOK run149_1) (partOK run149_2)))
theorem range125 : Region library 125 150 := (combine (combine (combine (combine cell125 (combine cell126 cell127)) (combine cell128 (combine cell129 cell130))) (combine (combine cell131 (combine cell132 cell133)) (combine cell134 (combine cell135 cell136)))) (combine (combine (combine cell137 (combine cell138 cell139)) (combine cell140 (combine cell141 cell142))) (combine (combine cell143 (combine cell144 cell145)) (combine (combine cell146 cell147) (combine cell148 cell149)))))
end Eight29.Proof
