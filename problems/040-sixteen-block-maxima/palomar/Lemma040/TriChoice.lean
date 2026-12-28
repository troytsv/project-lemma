module

public import Lemma040.TriMotion

@[expose] public section

namespace Capacity16.Pencil7.Tri
open Finset Hue Branch
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

/-- Only the indicated tests must occur. No uniqueness or exclusion is imposed. -/
def Selection (w x y z : Hue) : Prop :=
  ∀ A : Family, mark 0 w ∈ A → mark 1 x ∈ A → mark 2 y ∈ A → mark 3 z ∈ A → Reaches A

private theorem rotate {w x y z : Hue} (s : Selection w y z x) : Selection w x y z := by
  intro A h₀ h₁ h₂ h₃
  obtain ⟨e,he,imgs⟩ := turn
  apply before he
  exact s _ ((corresponding (imgs w).1).mpr h₀) ((corresponding (imgs y).2.2.1).mpr h₂)
    ((corresponding (imgs z).2.2.2).mpr h₃) ((corresponding (imgs x).2.1).mpr h₁)

private theorem change_edges {w x y z : Hue} {f : Hue → Hue} (p : Recolor f)
    (s : Selection (f w) (f x) (f y) (f z)) : Selection w x y z := by
  intro A h₀ h₁ h₂ h₃
  obtain ⟨e,he,imgs⟩ := p
  apply before he
  exact s _ ((corresponding (imgs w).1).mpr h₀) ((corresponding (imgs x).2.1).mpr h₁)
    ((corresponding (imgs y).2.2.1).mpr h₂) ((corresponding (imgs z).2.2.2).mpr h₃)

private theorem anchor (i : Nat) (x y z : Hue) (hi : i < 6)
    (yes : takeAt i = {mark 0 a,mark 1 x,mark 2 y,mark 3 z})
    (no : omitAt i = ∅) : Selection a x y z := by
  intro A h₀ h₁ h₂ h₃
  refine done_here ⟨i,by omega,?_,?_⟩
  · rw [yes]
    intro X mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · rw [no]
    exact fun _ hx => (notMem_empty _ hx).elim

private def reps : List (Hue × Hue × Hue) :=
  [(a,a,a),(a,a,b),(a,b,b),(a,b,c),(b,b,b),(b,b,c)]

private theorem start {x y z : Hue} (h : (x,y,z) ∈ reps) : Selection a x y z := by
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact anchor 0 a a a (by decide) rfl rfl
  · exact anchor 1 a a b (by decide) rfl rfl
  · exact anchor 2 a b b (by decide) rfl rfl
  · exact anchor 3 a b c (by decide) rfl rfl
  · exact anchor 4 b b b (by decide) rfl rfl
  · exact anchor 5 b b c (by decide) rfl rfl

private def Cyclic (x y z : Hue) : Prop :=
  (x,y,z) ∈ reps ∨ (y,z,x) ∈ reps ∨ (z,x,y) ∈ reps

private theorem cycled {x y z : Hue} (h : Cyclic x y z) : Selection a x y z := by
  rcases h with p|p|p
  · exact start p
  · exact rotate (start p)
  · exact rotate (rotate (start p))

/-- The first edge is fixed. A cycle of the final three classes and an
    optional exchange of the two remaining edges suffice for all 27 tails. -/
theorem tails (x y z : Hue) : Selection a x y z := by
  have cases27 : Cyclic x y z ∨ Cyclic (bc x) (bc y) (bc z) := by
    unfold Cyclic
    cases x <;> cases y <;> cases z <;> decide +kernel
  rcases cases27 with s|s
  · exact cycled s
  · exact change_edges swap_bc (cycled s)

theorem selections (w x y z : Hue) : Selection w x y z := by
  cases w
  · exact tails x y z
  · exact change_edges swap_ab (tails (ab x) (ab y) (ab z))
  · exact change_edges swap_bc (change_edges swap_ab (tails (ab (bc x)) (ab (bc y)) (ab (bc z))))

def Blank (A : Family) (i : Nat) : Prop := ∀ x : Hue, mark i x ∉ A

private theorem omittedRow {A : Family} {i : Nat} (h : Blank A i) (j : Nat) (hj : j < 8)
    (noTake : takeAt j = ∅) (allOmitted : omitAt j = {mark i a,mark i b,mark i c}) :
    Reaches A := by
  refine done_here ⟨j,hj,by rw [noTake]; exact empty_subset _,?_⟩
  rw [allOmitted]
  intro X hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact h a
  · exact h b
  · exact h c

theorem absent {A : Family} {i : Nat} (hi : i < 4) (h : Blank A i) : Reaches A := by
  obtain ⟨e,he,imgs⟩ := turn
  have zero {B : Family} (blank : Blank B 0) := omittedRow blank 6 (by decide) rfl rfl
  have one {B : Family} (blank : Blank B 1) := omittedRow blank 7 (by decide) rfl rfl
  have two {B : Family} (blank : Blank B 2) : Reaches B := by
    apply before he
    exact one fun x hx => blank x ((corresponding (imgs x).2.2.1).mp hx)
  have u : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases u with rfl|rfl|rfl|rfl
  · exact zero h
  · exact one h
  · exact two h
  · apply before he
    exact two fun x hx => h x ((corresponding (imgs x).2.2.2).mp hx)

/-- The orientation step does not use capacities or the intersection assumptions. -/
theorem complete (A : Family) : Reaches A := by
  by_cases all : ∀ i : Nat, i < 4 → ∃ x : Hue, mark i x ∈ A
  · obtain ⟨w,hw⟩ := all 0 (by decide)
    obtain ⟨x,hx⟩ := all 1 (by decide)
    obtain ⟨y,hy⟩ := all 2 (by decide)
    obtain ⟨z,hz⟩ := all 3 (by decide)
    exact selections w x y z A hw hx hy hz
  · by_contra hn
    apply all
    intro i hi
    by_contra empty
    exact hn (absent hi fun x hx => empty ⟨x,hx⟩)

end Capacity16.Pencil7.Tri
