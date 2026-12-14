module

public import Zebra009.Remove
public import Zebra009.Endpoint

@[expose] public section

open scoped BigOperators

namespace Zebra

variable {h w c : ℕ}

def CutCheck (cuts : Fin c → Option (Cell h w) → Bool) : Prop :=
  ∀ j, cuts j none = false ∧
    ∃ a b : Cell h w, a ≠ b ∧ cuts j (some a) = true ∧ cuts j (some b) = true

theorem active_full : active (Finset.univ : Finset (Cell h w)) = Finset.univ := by
  ext u
  cases u <;> simp [active]

theorem active_hole (hole : Cell h w) :
    active (Finset.univ.erase hole) = Finset.univ.erase (some hole) := by
  ext u
  cases u <;> simp [active, Finset.mem_erase]

theorem survives_cuts (U : Finset (Cell h w))
    (cuts : Fin c → Option (Cell h w) → Bool) (good : CutCheck cuts)
    (survives : ∀ a b : Cell h w, a ≠ b → a ∈ U ∨ b ∈ U) :
    ∀ j, ∃ a ∈ active U, ∃ b ∈ active U, cuts j a ≠ cuts j b := by
  intro j
  obtain ⟨hd,a,b,hab,ha,hb⟩ := good j
  have dummy : none ∈ active U := Finset.mem_insert_self _ _
  rcases survives a b hab with huv | huv
  · exact ⟨none,dummy,some a,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,huv,rfl⟩),
      by rw [hd,ha]; decide⟩
  · exact ⟨none,dummy,some b,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b,huv,rfl⟩),
      by rw [hd,hb]; decide⟩

/-- Build a full-board certificate from a check against the unrestricted capacity. -/
def makeFull (y : Option (Cell h w) → ℤ) (z : Fin c → ℕ)
    (cuts : Fin c → Option (Cell h w) → Bool) (good : CutCheck cuts)
    (strict : capacity (augmented Move) y z cuts <
      2 * (2 * (∑ v, y v) + 2 * (∑ k, (z k : ℤ)))) :
    CapacityCert (Finset.univ : Finset (Cell h w)) where
  c := c
  y := y
  z := z
  cuts := cuts
  nontrivial := survives_cuts Finset.univ cuts good (fun a _ _ => Or.inl (Finset.mem_univ a))
  strict := by
    simpa only [capacity, restrictedAdj, active_full, Finset.mem_univ, true_and] using strict

theorem no_self_edge (hole : Cell h w) : ¬ augmented Move (some hole) (some hole) := by
  change ¬ ((max hole.1.val hole.1.val - min hole.1.val hole.1.val = 2 ∧
    max hole.2.val hole.2.val - min hole.2.val hole.2.val = 3) ∨
    (max hole.1.val hole.1.val - min hole.1.val hole.1.val = 3 ∧
    max hole.2.val hole.2.val - min hole.2.val hole.2.val = 2))
  simp

/-- Build a one-hole certificate using the full capacity and just one row correction. -/
def makeHole (hole : Cell h w) (y : Option (Cell h w) → ℤ) (z : Fin c → ℕ)
    (cuts : Fin c → Option (Cell h w) → Bool) (good : CutCheck cuts)
    (strict : capacity (augmented Move) y z cuts -
      2 * rowcap (augmented Move) y z cuts (some hole) <
      2 * (2 * ((∑ v, y v) - y (some hole)) + 2 * (∑ k, (z k : ℤ)))) :
    CapacityCert (Finset.univ.erase hole) where
  c := c
  y := y
  z := z
  cuts := cuts
  nontrivial := survives_cuts (Finset.univ.erase hole) cuts good (by
    intro a b hab
    by_cases ha : a = hole
    · exact Or.inr (Finset.mem_erase.mpr ⟨fun hb => hab (ha.trans hb.symm),Finset.mem_univ _⟩)
    · exact Or.inl (Finset.mem_erase.mpr ⟨ha,Finset.mem_univ _⟩))
  strict := by
    have hc := capacity_removeVertex (augmented Move) (aug_symm (fun {_ _} e => move_symm e))
      y z cuts (some hole) (no_self_edge hole)
    have he : capacity (restrictedAdj (Finset.univ.erase hole)) y z cuts =
        capacity (removeVertex (augmented Move) (some hole)) y z cuts := by
      simp only [capacity, restrictedAdj, active_hole, Finset.mem_erase, Finset.mem_univ,
        and_true, removeVertex]
    rw [he,hc,active_hole,sum_erase_weight _ _ (Finset.mem_univ _) y]
    exact strict

end Zebra
