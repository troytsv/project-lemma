module

public import Lemma040.SLRoutes

@[expose] public section

namespace Capacity16.Pencil7
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000


theorem orbit {a b c : Nat} (ha : a < 6) (hb : b < 6) (hc : c < 6) :
    Maps (a,b,c) := by
  have mb := mem_range.mpr hb
  have mc := mem_range.mpr hc
  have disj : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases disj with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (check0 b mb c mc).maps ⟨ha,hb,hc⟩
  · exact (check1 b mb c mc).maps ⟨ha,hb,hc⟩
  · exact (check2 b mb c mc).maps ⟨ha,hb,hc⟩
  · exact (check3 b mb c mc).maps ⟨ha,hb,hc⟩
  · exact (check4 b mb c mc).maps ⟨ha,hb,hc⟩
  · exact (check5 b mb c mc).maps ⟨ha,hb,hc⟩

end Capacity16.Pencil7
