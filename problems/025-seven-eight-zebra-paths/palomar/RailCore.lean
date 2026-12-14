module

public import ModCover
public import Separator

@[expose] public section

namespace Splice
open Zebra Finset

def removed (n j : ℕ) : Prop :=
  if n%6=3 then j%6≠0 ∧ j%6≠2 ∧ j≠1 ∧ j+2≠n else 2 ≤ j ∧ j+2<n
def kept (n j : ℕ) : Prop :=
  n%6≠3 ∨ j=3 ∨ (j%6≠3 ∧ j%6≠5)
instance (n j : ℕ) : Decidable (removed n j) := by unfold removed; infer_instance
instance (n j : ℕ) : Decidable (kept n j) := by unfold kept; infer_instance
def cuts (n : ℕ) := (univ : Finset (Fin n)).filter fun j => removed n j.val
def reps (n : ℕ) := (univ : Finset (Fin n)).filter fun j => kept n j.val
def bonus (n : ℕ) : ℕ := if n%6=3 then 5 else 4

/-- Every cut column has an outer representative, with four or five left over. -/
theorem margin {n : ℕ} (hn : 9 ≤ n) : (cuts n).card + bonus n ≤ (reps n).card := by
  let shift := if n%6=3 then 3 else 2
  let f := fun i : Fin n => i.val - shift
  let g := fun i : ℕ => if i=4 then 3 else if i=3 ∧ n%6=3 then n-5 else n-1-i
  let A := (cuts n).image f
  let B := (range (bonus n)).image g
  have ax (j) (hj : j ∈ cuts n) := (mem_filter.mp hj).2
  have inj : Set.InjOn f ↑(cuts n) := by
    intro i hi j hj e
    have x := ax i hi
    have y := ax j hj
    apply Fin.ext
    unfold f shift at e
    unfold removed at x y
    split_ifs at * <;> omega
  have injB : Set.InjOn g ↑(range (bonus n)) := by
    intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    unfold bonus at a b
    unfold g at e
    split_ifs at * <;> omega
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,e⟩ := mem_image.mp hb
    have h := ax i hi
    have b := mem_range.mp hj
    unfold bonus at b
    unfold g f shift at e
    unfold removed at h
    split_ifs at * <;> omega
  have sub : A ∪ B ⊆ (reps n).image Fin.val := by
    intro x hx
    suffices x<n ∧ kept n x from mem_image.mpr ⟨⟨x,this.1⟩,mem_filter.mpr ⟨mem_univ _,this.2⟩,rfl⟩
    rcases mem_union.mp hx with ha|hb
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have h := ax i hi
      unfold removed at h
      unfold kept f shift
      split_ifs at * <;> omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      have b := mem_range.mp hj
      unfold bonus at b
      unfold kept g
      split_ifs at * <;> omega
  have z := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ Fin.val_injective] at z
  unfold A B at z
  rwa [card_image_of_injOn inj,card_image_of_injOn injB,card_range] at z

def rail (n j s : ℕ) : ℕ :=
  if kept n j then 4*j+s else if j%6=3 then 12+s else 15-s

def rung (n j s : ℕ) : ℕ :=
  if removed n j then 0 else
    if n%6=3 ∧ j%6=0 then 12+s else
    if n%6=3 ∧ j%6=2 then 15-s else
    if j<2 then 4*(j+3)+s else 4*(j-3)+s

def paint {n : ℕ} (x : Cell 8 n) : ℕ :=
  let r := x.1.val
  let j := x.2.val
  if r=0 then rail n j 1 else if r=7 then rail n j 2 else
  if r=1 then 4*j+3 else if r=6 then 4*j+4 else
  if r=2 then rung n j 1 else if r=5 then rung n j 2 else 0

theorem horiz {n i j s : ℕ} (hn : 9 ≤ n) (hi : i<n) (hj : j<n)
    (h : i+3=j ∨ j+3=i) : rung n i s = 0 ∨ rung n i s = rail n j s := by
  unfold rung removed rail kept
  split_ifs <;> omega

theorem vert {n i j : ℕ} (hn : 9 ≤ n) (hi : i<n) (hj : j<n)
    (h : i+2=j ∨ j+2=i) :
    rung n i 1 = 0 ∨ rung n j 2 = 0 ∨ rung n i 1 = rung n j 2 := by
  unfold rung removed
  split_ifs <;> omega

#print axioms margin
#print axioms horiz
#print axioms vert
end Splice
