module

public import Dihedral020.Physical020
public import Dihedral020.Profile020
public import Dihedral020.Single020
public import Dihedral020.Double020

@[expose] public section

namespace Two020

/-- Either physical component of a sharp basis avoids exactly two residue classes
as its support modulo p. Both a single class and three or more are allowed here. -/
theorem no_two_cosets (p : ℕ) (prime : p.Prime) (hp : 7 ≤ p)
    (S : Finset (DihedralGroup (p*p))) (cover : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹=g)
    (size : S.card = 2*p+1) (reflections : Bool) : ¬ PhysicalTwoCosets S reflections := by
  let _ : Fact p.Prime := ⟨prime⟩
  intro hs
  obtain ⟨A,B,hsum,hm,hr,support,hv,hle⟩ := normalize_physical cover size hs
  have pos := Finset.card_pos.mpr hv
  have hu := pos.trans_le hle
  have sub : fiber A 0 ⊆ fiber (Finset.univ : Finset (G p)) 0 :=
    fun x hx => mem_fiber.mpr ⟨Finset.mem_univ x,(mem_fiber.mp hx).2⟩
  have bound := (Finset.card_le_card sub).trans_eq (row_card (0 : ZMod p))
  have hparts := two_card support
  obtain hs | ⟨ha,t,ht,hs⟩ := profile hp hu pos hle bound (fun j => (fiber B j).card)
      (by rw [sum_rows,hparts,hsum]) (by rw [sum_rows,hparts]; exact product_bound hm)
      (row_capacity support hm)
  · exact no_single hp A B support hr hs
  · exact no_double hp A B support hu pos (hparts.symm.trans ha) hm hr t ht hs

end Two020
