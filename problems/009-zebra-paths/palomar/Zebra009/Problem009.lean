module

public import Zebra009.B5x11Check
public import Zebra009.B5x12Check
public import Zebra009.B5x13Check
public import Zebra009.B15x9Check

@[expose] public section

namespace Zebra

private theorem maximal {h w m : ℕ} (yes : HasZebraPath h w m)
    (no : ¬ HasZebraPath h w (m+1)) : IsGreatest {t | HasZebraPath h w t} m := by
  refine ⟨yes,?_⟩
  intro t ht
  by_contra! hc
  obtain ⟨f,hf⟩ := ht
  exact no ⟨_,path_shorten (show m+1≤t by omega) hf⟩

theorem five_eleven : IsGreatest {t | HasZebraPath 5 11 t} 54 :=
  maximal B5x11.attained B5x11.excluded

theorem five_twelve : IsGreatest {t | HasZebraPath 5 12 t} 59 :=
  maximal B5x12.attained B5x12.excluded

theorem five_thirteen : IsGreatest {t | HasZebraPath 5 13 t} 63 :=
  maximal B5x13.attained B5x13.excluded

theorem fifteen_nine : IsGreatest {t | HasZebraPath 15 9 t} 133 :=
  maximal B15x9.attained B15x9.excluded

end Zebra
