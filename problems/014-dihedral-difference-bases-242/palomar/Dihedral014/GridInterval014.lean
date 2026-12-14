module

public import Dihedral014.Search014

@[expose] public section

namespace Normalized014

def Between (lo hi : Nat) : Prop := ∀ h, lo ≤ h → h < hi → check h = true

theorem between_checked (lo n : Nat)
    (done_ : ((List.range n).all (fun i => check (lo+i))) = true) : Between lo (lo+n) := by
  intro h hl hh
  have hh' : h-lo < n := by omega
  have := List.all_eq_true.mp done_ (h-lo) (List.mem_range.mpr hh')
  simpa [show lo+(h-lo)=h by omega] using this

theorem join {lo mid hi : Nat} (hl : Between lo mid) (hr : Between mid hi) : Between lo hi := by
  intro h a b
  by_cases hm : h < mid
  · exact hl h a hm
  · exact hr h (by omega) b

end Normalized014
