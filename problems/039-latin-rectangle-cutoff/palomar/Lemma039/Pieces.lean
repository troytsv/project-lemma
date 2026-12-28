module

public import Lemma039.Sections

@[expose] public section

open Finset
namespace LatinGrid
namespace Strip
variable {k n w s : ℕ} (g : Strip n w)

/-- The preimage of one destination bin is exactly three disjoint pieces,
including the possibly empty boundary pieces. -/
theorem pieces (d : g.Idx) (u : Coin w) (p : Fin n) :
    (if g.land u p = d then (1:ℚ) else 0) =
      (if g.lo d - g.flap d.val u ≤ p.val ∧ p.val < g.lo d then (1:ℚ) else 0) +
      (if g.lo d + g.flap d.val u ≤ p.val ∧ p.val < g.hi d - g.flap (d.val+1) u
        then (1:ℚ) else 0) +
      (if g.hi d ≤ p.val ∧ p.val < g.hi d + g.flap (d.val+1) u then (1:ℚ) else 0) := by
  have h := g.land_iff u p d
  have hu := g.safe d u
  unfold Admits at h
  simp only [h]
  split_ifs <;> first | norm_num; done | exfalso; omega

theorem lengths_add (d : g.Idx) (u : Coin w) :
    ((g.lo d:ℚ) - (↑(g.lo d - g.flap d.val u:ℕ):ℚ)) +
    ((↑(g.hi d - g.flap (d.val+1) u:ℕ):ℚ) - (↑(g.lo d + g.flap d.val u:ℕ):ℚ)) +
    ((↑(g.hi d + g.flap (d.val+1) u:ℕ):ℚ) - g.hi d) = g.len d := by
  have ha := g.safe d u
  have hb := g.bounds d
  have hr := g.flap_bound (d.val+1) u
  rw [Nat.cast_sub ha.1, Nat.cast_sub (show g.flap (d.val+1) u ≤ g.hi d by omega),
    len,Nat.cast_sub (show g.lo d ≤ g.hi d by omega)]
  push_cast
  ring

theorem land_card (d : g.Idx) (u : Coin w) :
    (univ.filter fun p => g.land u p = d).card = g.len d := by
  have h := g.safe d u
  have hb := g.bounds d
  have eq := sum_congr (s₁:=univ) rfl (fun p _ => g.pieces d u p)
  rw [sum_boole,sum_add_distrib,sum_add_distrib] at eq
  rw [section_mass (Nat.sub_le (g.lo d) (g.flap d.val u)) (by omega : g.lo d ≤ n),
      section_mass h.2.1 (by omega : g.hi d - g.flap (d.val+1) u ≤ n),
      section_mass (Nat.le_add_right _ _) h.2.2,g.lengths_add] at eq
  exact_mod_cast eq

theorem assign_card (d : g.Idx) (u : Coin w) (P : Equiv.Perm (Fin n)) :
    (univ.filter fun x => g.land u (P x) = d).card = g.len d := by
  have h := Equiv.sum_comp P (fun p => if g.land u p = d then (1:ℕ) else 0)
  simp only [sum_boole,Nat.cast_id] at h
  exact h.trans (g.land_card d u)

theorem assign_window (d : g.Idx) (u : Coin w) (P : Layout k n)
    (hs : Sparse s P) (x : Fin n) :
    (∑ i, if g.land u (P i x) = d then (1:ℚ) else 0) ≤
      density k n * (g.len d:ℚ) + 3900*s := by
  have h := g.safe d u
  have hb := g.bounds d
  simp only [pieces, sum_add_distrib]
  have hl := hs x _ _ (Nat.sub_le (g.lo d) (g.flap d.val u)) (by omega)
  have hm := hs x _ _ h.2.1 (by omega)
  have hr := hs x _ _ (Nat.le_add_right _ _) h.2.2
  refine (add_le_add (add_le_add hl hm) hr).trans_eq ?_
  rw [← g.lengths_add d u]
  ring

end Strip
end LatinGrid
