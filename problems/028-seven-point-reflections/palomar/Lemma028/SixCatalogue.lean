module

public import Lemma028.SixBlock01
public import Lemma028.SixBlock02
public import Lemma028.SixBlock03
public import Lemma028.SixBlock04
public import Lemma028.SixBlock05
public import Lemma028.SixBlock06
public import Lemma028.SixBlock07
public import Lemma028.SixBlock08
public import Lemma028.SixBlock09
public import Lemma028.SixBlock10
public import Lemma028.SixBlock11
public import Lemma028.SixBlock12

@[expose] public section

namespace Reflection019.Extension

theorem catalogue_checked {b : List ℤ} (h : b ∈ fiveCatalogue) : checkBase b = true := by
  have allChecked : fiveCatalogue.all checkBase = true := by
    change (((fiveCatalogue.drop 0).take 12) ++
      ((fiveCatalogue.drop 12).take 12) ++
      ((fiveCatalogue.drop 24).take 12) ++
      ((fiveCatalogue.drop 36).take 12) ++
      ((fiveCatalogue.drop 48).take 12) ++
      ((fiveCatalogue.drop 60).take 12) ++
      ((fiveCatalogue.drop 72).take 12) ++
      ((fiveCatalogue.drop 84).take 12) ++
      ((fiveCatalogue.drop 96).take 12) ++
      ((fiveCatalogue.drop 108).take 12) ++
      ((fiveCatalogue.drop 120).take 12) ++
      ((fiveCatalogue.drop 132).take 12)).all checkBase = true
    simp only [List.all_append, checked01, checked02, checked03, checked04, checked05, checked06, checked07, checked08, checked09, checked10, checked11, checked12, Bool.true_and]
  exact List.all_eq_true.mp allChecked _ h

end Reflection019.Extension
