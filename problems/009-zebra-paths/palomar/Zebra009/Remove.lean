module

public import Zebra009.CycleBound

@[expose] public section

open scoped BigOperators

namespace Zebra

variable {V : Type*} {c : ℕ}

def removeVertex (adj : V → V → Prop) (h : V) (a b : V) : Prop :=
  a ≠ h ∧ b ≠ h ∧ adj a b

instance [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (h : V) :
    DecidableRel (removeVertex adj h) := fun a b => by unfold removeVertex; infer_instance

def rowcap [Fintype V] (adj : V → V → Prop) [DecidableRel adj]
    (y : V → ℤ) (z : Fin c → ℕ) (cuts : Fin c → V → Bool) (h : V) : ℤ :=
  ∑ b, if adj h b then max 0 (edgeScore y z cuts h b) else 0

theorem capacity_removeVertex [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hs : ∀ ⦃a b⦄, adj a b → adj b a)
    (y : V → ℤ) (z : Fin c → ℕ) (cuts : Fin c → V → Bool) (h : V) (hh : ¬ adj h h) :
    capacity (removeVertex adj h) y z cuts = capacity adj y z cuts - 2 * rowcap adj y z cuts h := by
  let g := fun a b => if adj a b then max 0 (edgeScore y z cuts a b) else 0
  let g' := fun a b => if removeVertex adj h a b then max 0 (edgeScore y z cuts a b) else 0
  have hscore (a b : V) : edgeScore y z cuts a b = edgeScore y z cuts b a := by
    simp only [edgeScore, add_comm (y a) (y b)]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : cuts k a = cuts k b
    · simp [hk]
    · simp [hk, Ne.symm hk]
  have hsym (a b : V) : g a b = g b a := by
    by_cases hab : adj a b
    · simp [g, hab, hs hab, hscore a b]
    · have hba : ¬ adj b a := fun hba => hab (hs hba)
      simp [g, hab, hba]
  have hentry (a b : V) : g' a b = g a b - (if a = h then g a b else 0) -
      (if b = h then g a b else 0) := by
    by_cases ha : a = h <;> by_cases hb : b = h <;>
      simp [g', removeVertex, ha, hb, g, hh]
  calc
    capacity (removeVertex adj h) y z cuts = ∑ a, ∑ b, g' a b := rfl
    _ = (∑ a, ∑ b, g a b) - (∑ b, g h b) - (∑ a, g a h) := by
      simp_rw [hentry, Finset.sum_sub_distrib]
      simp
    _ = capacity adj y z cuts - 2 * rowcap adj y z cuts h := by
      simp_rw [hsym _ h]
      change (∑ a, ∑ b, g a b) - (∑ b, g h b) - (∑ a, g h a) =
        (∑ a, ∑ b, g a b) - 2 * (∑ b, g h b)
      omega

theorem sum_erase_weight [DecidableEq V] (active : Finset V) (h : V) (hh : h ∈ active)
    (y : V → ℤ) : ∑ x ∈ active.erase h, y x = (∑ x ∈ active, y x) - y h := by
  have he := active.sum_erase_add y hh
  omega

end Zebra
