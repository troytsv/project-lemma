module

public import Lemma040.PTRoots

@[expose] public section

namespace Capacity16.Pencil7.Branch
set_option autoImplicit false

/-- The same 23 trees exclude both integer targets. At the triangle record
    we require the additional choice on this very family. -/
theorem small {k v r : Nat} {B : Family} {u : Mask → Nat}
    (n : Normal k v r B u) (tri : r = 0 → Triangle B) :
    ¬ ((v = 65 ∧ k = 19) ∨ (v = 82 ∧ k = 24)) := by
  obtain ⟨i,hi,h,z⟩ := enter n tri
  obtain ⟨t,ok⟩ := covered n.idx hi
  exact reject n t h z ok

end Capacity16.Pencil7.Branch
