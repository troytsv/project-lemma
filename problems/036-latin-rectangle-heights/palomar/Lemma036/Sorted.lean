module

public import Lemma036.Williams

@[expose] public section

namespace LatinGrid
open Finset
variable {n m : ℕ} [NeZero m]

def key (r : Fin n → ℕ) (x : Fin n) := n*r x + x.val

def tie (x z : Fin n) : ℕ := if z < x then 1 else 0

theorem key_lt {r : Fin n → ℕ} {z x : Fin n} :
    key r z < key r x ↔ r z < r x + tie x z := by
  have aux (a b : Fin n) (h : r a < r b) : n*r a+n ≤ n*r b := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left n h
  unfold tie key
  have hx := x.isLt
  have hz := z.isLt
  rcases lt_trichotomy (r z) (r x) with h|h|h
  · have := aux z x h
    split <;> omega
  · rw [h]
    split <;> omega
  · have := aux x z h
    split <;> omega

theorem key_inj (r : Fin n → ℕ) : Function.Injective (key r) := by
  intro x z h
  by_contra hx
  have a := (key_lt (r := r) (z:=x) (x:=z)).not.mp (not_lt.mpr h.ge)
  have b := (key_lt (r := r) (z:=z) (x:=x)).not.mp (not_lt.mpr h.le)
  unfold tie at *
  split_ifs at * <;> omega

def earlier (r : Fin n → ℕ) (x : Fin n) := univ.filter fun z => key r z < key r x

theorem earlier_card (r : Fin n → ℕ) (x : Fin n) : #(earlier r x) < n := by
  have h : earlier r x ⊂ univ := by
    refine ⟨subset_univ _,fun bad => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (bad (mem_univ x))).2
  simpa using card_lt_card h

theorem earlier_lt {r : Fin n → ℕ} {x y : Fin n} (h : key r x < key r y) :
    #(earlier r x) < #(earlier r y) := by
  apply card_lt_card
  refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hz).2).trans h⟩,?_⟩
  intro hs
  exact lt_irrefl _ (mem_filter.mp (hs (show x ∈ earlier r y from
    mem_filter.mpr ⟨mem_univ _,h⟩))).2

def slot (r : Fin n → ℕ) (x : Fin n) : Fin n := ⟨_,earlier_card r x⟩

theorem slot_inj (r : Fin n → ℕ) : Function.Injective (slot r) := by
  intro x y he
  have e : #(earlier r x) = #(earlier r y) := congrArg Fin.val he
  rcases lt_trichotomy (key r x) (key r y) with h|h|h
  · exact False.elim ((earlier_lt h).ne e)
  · exact key_inj r h
  · exact False.elim ((earlier_lt h).ne e.symm)

noncomputable def sorted (r : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (slot_inj r))

theorem sorted_val (r : Fin n → ℕ) (x : Fin n) :
    ((sorted r x).val:ℚ) = ∑ z : Fin n, if r z < r x + tie x z then (1:ℚ) else 0 := by
  change (#(earlier r x):ℚ) = _
  simp only [earlier, key_lt, sum_boole]

theorem sorted_lt {r : Fin n → ℕ} {x y : Fin n} (h : r x < r y + tie y x) :
    (sorted r x).val < (sorted r y).val := earlier_lt (key_lt.mpr h)

abbrev Draw (m n : ℕ) := Fin n → Route m

noncomputable def placed (f : Draw m n) (j : ZMod m) : Equiv.Perm (Fin n) :=
  sorted (fun x => tier (f x) j)

end LatinGrid
