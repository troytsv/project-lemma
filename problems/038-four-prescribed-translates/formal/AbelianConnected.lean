import AbelianBound
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Exact surplus of a connected incidence graph

The two parts are rows and sums. The cut criterion uses no ambient graph.
A tree can be peeled down to the empty set since every nonempty subfamily
has a row sharing at most one of its labels with other rows of that subfamily.
-/

namespace AbelianTriple
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def Connected (S T : Finset G) : Prop :=
  S.Nonempty ∧ ∀ A ⊆ S, A.Nonempty → A ≠ S → ¬ Disjoint (sums A T) (sums (S \ A) T)

def Peels (S T : Finset G) : Prop :=
  ∀ B ⊆ S, B.Nonempty →
    ∃ x ∈ B, (sums {x} T ∩ sums (B.erase x) T).card ≤ 1

variable {S T A : Finset G}

/-- Inside one connected component, adding rows along overlaps can add at
most two new sums at a time. Start from any nonempty collection of rows. -/
lemma grow (n : T.card = 3) (c : Connected S T) (sub : A ⊆ S) (pa : A.Nonempty) :
    (sums S T).card + 2*A.card ≤ (sums A T).card + 2*S.card := by
  let P := S.powerset.filter fun B => A ⊆ B ∧
    (sums B T).card + 2*A.card ≤ (sums A T).card + 2*B.card
  have ha : A ∈ P := mem_filter.mpr ⟨mem_powerset.mpr sub,Subset.refl _,le_rfl⟩
  obtain ⟨B,hB,big⟩ := exists_max_image P Finset.card ⟨A,ha⟩
  obtain ⟨bs,ab,le⟩ := mem_filter.mp hB
  have bs' := mem_powerset.mp bs
  by_cases e : B = S
  · exact e ▸ le
  obtain ⟨z,old,new⟩ := not_disjoint_iff.mp (c.2 B bs' (pa.mono ab) e)
  obtain ⟨x,hx,i,hi,xi⟩ := mem_sums.mp new
  obtain ⟨xs,xb⟩ := mem_sdiff.mp hx
  have touch : 0 < (sums {x} T ∩ sums B T).card :=
    card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_sums.mpr ⟨x,mem_singleton_self _,i,hi,xi⟩,old⟩⟩
  have one := add_row x B T n
  have more := card_insert_of_notMem xb
  have ok : insert x B ∈ P := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨xs,bs'⟩),
     ab.trans (subset_insert _ _),by omega⟩
  have := big _ ok
  omega

lemma connected_upper (n : T.card = 3) (c : Connected S T) :
    (sums S T).card ≤ 2*S.card+1 := by
  obtain ⟨x,hx⟩ := c.1
  have inS : ({x} : Finset G) ⊆ S := singleton_subset_iff.mpr hx
  have step := grow n c inS (singleton_nonempty x)
  rw [row_size,n,card_singleton] at step
  omega

lemma Peels.lower (n : T.card = 3) (peel : Peels S T) (ne : S.Nonempty) :
    2*S.card+1 ≤ (sums S T).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx,h⟩ := peel S (Subset.refl _) ne
    by_cases pos : (S.erase x).Nonempty
    · have small := ih (S.erase x) (erase_ssubset hx)
        (fun B hB => peel B (hB.trans (erase_subset _ _))) pos
      have step := leaf_gain n hx h
      have len := card_erase_add_one hx
      omega
    · have eq := insert_erase hx
      rw [not_nonempty_iff_eq_empty.mp pos] at eq
      rw [← eq, show insert x (∅ : Finset G) = {x} by rfl,row_size,n,card_singleton]

/-- An isolated connected piece has two sums per row and, precisely when
it can be peeled, one extra. No assumptions on rows outside S are needed. -/
theorem connected_excess (S T : Finset G) (ap : Free S) (f : Free T) (n : T.card = 3)
    (c : Connected S T) :
    ((sums S T).card = 2*S.card ∨ (sums S T).card = 2*S.card+1) ∧
    ((sums S T).card = 2*S.card+1 ↔ Peels S T) := by
  have hi := connected_upper n c
  have lo := sum_bound S T ap f n
  refine ⟨by omega,?_,fun peel => le_antisymm hi (peel.lower n c.1)⟩
  intro eq A sub ne
  by_contra! d
  have dense : Rows.Dense A T := dense_iff.mpr d
  have tight := Rows.dense_count (ap.subset sub) f n dense
  have growA := grow n c sub ne
  omega

end AbelianTriple
