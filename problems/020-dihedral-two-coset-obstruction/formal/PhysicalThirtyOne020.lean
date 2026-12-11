import OneOverlap31Complete
import PhysicalSpecification020

namespace OneOverlap020.PhysicalSpecification

theorem excludes_26_37_at_thirty_one (S : Finset (DihedralGroup (31*31)))
    (h : DifferenceBasis S) : ¬ HasSplit S 26 37 :=
  fun split => Table31.physical31 S h ((legacy_hasSplit S 26 37).1 split)

theorem excludes_sharp_one_surplus_at_thirty_one (S : Finset (DihedralGroup (31*31)))
    (h : DifferenceBasis S) :
    ¬ (S.card = 63 ∧ (rotationExponents S).card * (reflectionExponents S).card = 962) :=
  excludes_sharp_one_surplus_of_excludes_split (s := 5) (by decide) S
    (excludes_26_37_at_thirty_one S h)

#print axioms excludes_26_37_at_thirty_one
#print axioms excludes_sharp_one_surplus_at_thirty_one

end OneOverlap020.PhysicalSpecification
