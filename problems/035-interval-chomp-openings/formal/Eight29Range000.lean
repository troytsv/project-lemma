import Eight29Catalog
import Eight29Proof000
import Eight29Proof001
import Eight29Proof002
import Eight29Proof003
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cell0 : Region library 0 1 := region (by decide) head0 (chain (partOK run0_0) (partOK run0_1))
theorem cell1 : Region library 1 2 := region (by decide) head1 (chain (partOK run1_0) (chain (partOK run1_1) (partOK run1_2)))
theorem cell2 : Region library 2 3 := region (by decide) head2 (chain (chain (partOK run2_0) (partOK run2_1)) (chain (partOK run2_2) (partOK run2_3)))
theorem cell3 : Region library 3 4 := region (by decide) head3 (chain (chain (partOK run3_0) (partOK run3_1)) (chain (partOK run3_2) (partOK run3_3)))
theorem cell4 : Region library 4 5 := region (by decide) head4 (chain (chain (partOK run4_0) (partOK run4_1)) (chain (partOK run4_2) (partOK run4_3)))
theorem cell5 : Region library 5 6 := region (by decide) head5 (chain (partOK run5_0) (chain (partOK run5_1) (partOK run5_2)))
theorem cell6 : Region library 6 7 := region (by decide) head6 (chain (partOK run6_0) (chain (partOK run6_1) (partOK run6_2)))
theorem cell7 : Region library 7 8 := region (by decide) head7 (chain (partOK run7_0) (chain (partOK run7_1) (partOK run7_2)))
theorem cell8 : Region library 8 9 := region (by decide) head8 (chain (partOK run8_0) (chain (partOK run8_1) (partOK run8_2)))
theorem cell9 : Region library 9 10 := region (by decide) head9 (chain (partOK run9_0) (chain (partOK run9_1) (partOK run9_2)))
theorem cell10 : Region library 10 11 := region (by decide) head10 (chain (partOK run10_0) (chain (partOK run10_1) (partOK run10_2)))
theorem cell11 : Region library 11 12 := region (by decide) head11 (chain (partOK run11_0) (partOK run11_1))
theorem cell12 : Region library 12 13 := region (by decide) head12 (chain (partOK run12_0) (partOK run12_1))
theorem cell13 : Region library 13 14 := region (by decide) head13 (chain (partOK run13_0) (partOK run13_1))
theorem cell14 : Region library 14 15 := region (by decide) head14 (chain (partOK run14_0) (partOK run14_1))
theorem cell15 : Region library 15 16 := absent 15 (by decide) (by decide +kernel)
theorem cell16 : Region library 16 17 := absent 16 (by decide) (by decide +kernel)
theorem cell17 : Region library 17 18 := absent 17 (by decide) (by decide +kernel)
theorem cell18 : Region library 18 19 := absent 18 (by decide) (by decide +kernel)
theorem cell19 : Region library 19 20 := absent 19 (by decide) (by decide +kernel)
theorem cell20 : Region library 20 21 := absent 20 (by decide) (by decide +kernel)
theorem cell21 : Region library 21 22 := absent 21 (by decide) (by decide +kernel)
theorem cell22 : Region library 22 23 := region (by decide) head22 (partOK run22_0)
theorem cell23 : Region library 23 24 := region (by decide) head23 (chain (partOK run23_0) (partOK run23_1))
theorem cell24 : Region library 24 25 := region (by decide) head24 (chain (partOK run24_0) (partOK run24_1))
theorem range0 : Region library 0 25 := (combine (combine (combine (combine cell0 (combine cell1 cell2)) (combine cell3 (combine cell4 cell5))) (combine (combine cell6 (combine cell7 cell8)) (combine cell9 (combine cell10 cell11)))) (combine (combine (combine cell12 (combine cell13 cell14)) (combine cell15 (combine cell16 cell17))) (combine (combine cell18 (combine cell19 cell20)) (combine (combine cell21 cell22) (combine cell23 cell24)))))
end Eight29.Proof
