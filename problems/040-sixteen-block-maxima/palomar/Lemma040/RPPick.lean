module

public import Lemma040.RPDefs
public import Lemma040.HSMass

@[expose] public section

namespace Heavy16.Price
open Finset
set_option autoImplicit false

/-- Removing any positive four costs at most 35 in five times the mass,
while the lower bound for that quantity grows by 57 per extra four. -/
theorem any_eleven {A J : Family} {v : Weight} (h : Bounds A v)
    (s : J ⊆ fours A v) (n : J.card = 11) : Eleven A J v := by
  refine ⟨fun _ hs => (mem_four (s hs)).1, n, fun _ hs => (mem_four (s hs)).2.2, ?_⟩
  have room := card_le_card s
  rw [n] at room
  have room' : (11 : ℝ) ≤ (fours A v).card := by exact_mod_cast room
  have tail : (∑ S ∈ fours A v \ J, v S) ≤ ∑ _S ∈ fours A v \ J, (7 : ℝ) := by
    apply sum_le_sum
    intro S hs
    have a := mem_four (mem_sdiff.mp hs).1
    exact h.weight S a.1 a.2.2
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset s, n, Nat.cast_sub room,
    Nat.cast_ofNat] at tail
  have bound := h.high
  unfold t U at bound
  rw [← sum_sdiff s] at bound
  linarith only [tail, bound, room']

theorem extract {A : Family} {v : Weight} (h : Bounds A v)
    (n : 11 ≤ t A v) : ∃ J, Eleven A J v := by
  unfold t at n
  obtain ⟨J, s, c⟩ := Finset.exists_subset_card_eq n
  exact ⟨J, any_eleven h s c⟩

end Heavy16.Price
