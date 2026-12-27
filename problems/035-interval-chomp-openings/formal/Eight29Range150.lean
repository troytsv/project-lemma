import Eight29Catalog
import Eight29Proof091
import Eight29Proof092
import Eight29Proof093
import Eight29Proof094
import Eight29Proof095
import Eight29Proof096
import Eight29Proof097
import Eight29Proof098
import Eight29Proof099
import Eight29Proof100
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cell150 : Region library 150 151 := region (by decide) head150 (chain (partOK run150_0) (partOK run150_1))
theorem cell151 : Region library 151 152 := region (by decide) head151 (chain (partOK run151_0) (partOK run151_1))
theorem cell152 : Region library 152 153 := region (by decide) head152 (chain (chain (partOK run152_0) (partOK run152_1)) (chain (partOK run152_2) (partOK run152_3)))
theorem cell153 : Region library 153 154 := region (by decide) head153 (chain (chain (partOK run153_0) (partOK run153_1)) (chain (partOK run153_2) (chain (partOK run153_3) (partOK run153_4))))
theorem cell154 : Region library 154 155 := region (by decide) head154 (chain (chain (partOK run154_0) (partOK run154_1)) (chain (partOK run154_2) (chain (partOK run154_3) (partOK run154_4))))
theorem cell155 : Region library 155 156 := region (by decide) head155 (chain (chain (partOK run155_0) (partOK run155_1)) (chain (partOK run155_2) (chain (partOK run155_3) (partOK run155_4))))
theorem cell156 : Region library 156 157 := region (by decide) head156 (chain (chain (partOK run156_0) (partOK run156_1)) (chain (partOK run156_2) (chain (partOK run156_3) (partOK run156_4))))
theorem cell157 : Region library 157 158 := region (by decide) head157 (chain (chain (partOK run157_0) (partOK run157_1)) (chain (partOK run157_2) (chain (partOK run157_3) (partOK run157_4))))
theorem cell158 : Region library 158 159 := region (by decide) head158 (chain (chain (partOK run158_0) (partOK run158_1)) (chain (partOK run158_2) (chain (partOK run158_3) (partOK run158_4))))
theorem cell159 : Region library 159 160 := region (by decide) head159 (chain (chain (partOK run159_0) (partOK run159_1)) (chain (partOK run159_2) (chain (partOK run159_3) (partOK run159_4))))
theorem cell160 : Region library 160 161 := region (by decide) head160 (chain (chain (partOK run160_0) (partOK run160_1)) (chain (partOK run160_2) (chain (partOK run160_3) (partOK run160_4))))
theorem cell161 : Region library 161 162 := region (by decide) head161 (chain (chain (partOK run161_0) (partOK run161_1)) (chain (partOK run161_2) (chain (partOK run161_3) (partOK run161_4))))
theorem cell162 : Region library 162 163 := region (by decide) head162 (chain (chain (partOK run162_0) (partOK run162_1)) (chain (partOK run162_2) (chain (partOK run162_3) (partOK run162_4))))
theorem cell163 : Region library 163 164 := region (by decide) head163 (chain (chain (partOK run163_0) (partOK run163_1)) (chain (partOK run163_2) (chain (partOK run163_3) (partOK run163_4))))
theorem cell164 : Region library 164 165 := region (by decide) head164 (chain (chain (partOK run164_0) (partOK run164_1)) (chain (partOK run164_2) (partOK run164_3)))
theorem cell165 : Region library 165 166 := region (by decide) head165 (chain (partOK run165_0) (chain (partOK run165_1) (partOK run165_2)))
theorem cell166 : Region library 166 167 := region (by decide) head166 (chain (partOK run166_0) (partOK run166_1))
theorem cell167 : Region library 167 168 := region (by decide) head167 (chain (partOK run167_0) (partOK run167_1))
theorem cell168 : Region library 168 169 := region (by decide) head168 (chain (partOK run168_0) (partOK run168_1))
theorem cell169 : Region library 169 170 := region (by decide) head169 (chain (partOK run169_0) (partOK run169_1))
theorem cell170 : Region library 170 171 := region (by decide) head170 (chain (partOK run170_0) (partOK run170_1))
theorem cell171 : Region library 171 172 := region (by decide) head171 (partOK run171_0)
theorem cell172 : Region library 172 173 := region (by decide) head172 (partOK run172_0)
theorem cell173 : Region library 173 174 := region (by decide) head173 (chain (partOK run173_0) (partOK run173_1))
theorem cell174 : Region library 174 175 := region (by decide) head174 (chain (partOK run174_0) (partOK run174_1))
theorem range150 : Region library 150 175 := (combine (combine (combine (combine cell150 (combine cell151 cell152)) (combine cell153 (combine cell154 cell155))) (combine (combine cell156 (combine cell157 cell158)) (combine cell159 (combine cell160 cell161)))) (combine (combine (combine cell162 (combine cell163 cell164)) (combine cell165 (combine cell166 cell167))) (combine (combine cell168 (combine cell169 cell170)) (combine (combine cell171 cell172) (combine cell173 cell174)))))
end Eight29.Proof
