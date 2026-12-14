module

public import Mills018.Completion.Physical27

@[expose] public section

open Finset
namespace Mills018.Threshold.End27

/-- The twenty incidence masks from the published 002 common support.
A point of type a lies in precisely the blocks whose bits are set. -/
private def masks : Fin 20 → ℕ :=
  ![401,1110,1334,2188,3585,4632,6434,6465,6472,6496,8235,8964,13440,14656,17120,17672,19074,20485,21122,26640]
private def used (a : Fin 20) (j : Fin 15) : Bool := (masks a).testBit j.val

/-- Base capacities 13 through 21 inclusive, then a common 9-capacity step. -/
private def seed : Fin 9 → Fin 20 → ℕ :=
  ![![3,4,0,3,3,3,3,0,0,1,4,3,3,0,4,3,0,3,0,3],
    ![3,5,0,3,3,3,2,0,1,1,4,3,3,1,5,3,0,3,0,3],
    ![3,6,0,3,3,3,3,0,1,1,5,3,3,1,6,3,0,3,0,3],
    ![3,5,0,4,4,4,1,0,0,3,5,3,4,0,5,3,0,4,0,4],
    ![4,5,0,4,4,4,1,0,0,4,5,4,4,0,5,4,0,4,0,4],
    ![4,6,0,4,4,4,2,0,0,4,6,4,4,0,6,4,0,4,0,4],
    ![4,7,0,4,4,4,2,0,1,3,6,4,4,1,7,4,0,4,0,4],
    ![4,7,1,4,4,4,1,1,1,3,7,4,4,1,6,4,1,4,1,4],
    ![4,8,1,4,4,4,2,1,1,3,8,4,4,1,7,4,1,4,1,4]]

private def step : Fin 20 → ℕ := ![2,3,0,2,2,2,1,0,0,2,3,2,2,0,3,2,0,2,0,2]

private def extra : Fin 20 → ℕ := ![7,13,0,7,7,7,5,0,2,4,11,7,7,2,13,7,0,7,0,7]

/-- A guaranteed construction size. The two short rows do not assert optimality. -/
def top (k : ℕ) : ℕ := 10*k/3 - if k = 16 ∨ k = 25 then 1 else 0

private def column (j : Fin 15) := univ.filter fun a => used a j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem baseFits : ∀ r : Fin 9,
    (∑ a, seed r a) = top (13+r.val) ∧
    ∀ j, (∑ a ∈ column j, seed r a) ≤ 13+r.val := by decide

private theorem stepFits :
    (∑ a, step a) = 30 ∧ ∀ j, (∑ a ∈ column j, step a) ≤ 9 := by decide

set_option maxRecDepth 8000 in
private theorem allMeet : ∀ a b, ∃ j, used a j = true ∧ used b j = true := by decide

private theorem multiplicities (k : ℕ) (hk : 13 ≤ k) :
    ∃ n : Fin 20 → ℕ, (∑ a, n a) = top k ∧
      ∀ j, (∑ a ∈ column j, n a) ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases low : k ≤ 21
    · let r : Fin 9 := ⟨k-13,by omega⟩
      have eq : 13+r.val = k := by dsimp [r]; omega
      have fit := baseFits r
      rw [eq] at fit
      exact ⟨seed r,fit⟩
    by_cases special : k = 34
    · subst k
      exact ⟨extra, by decide⟩
    obtain ⟨n,hm,hc⟩ := ih (k-9) (by omega) (by omega)
    refine ⟨fun a => n a + step a,?_,?_⟩
    · rw [sum_add_distrib,hm,stepFits.1]
      unfold top
      split_ifs <;> omega
    · intro j
      rw [sum_add_distrib]
      have stepCap := stepFits.2 j
      have := hc j
      omega

/-- Delete arbitrary points down to the requested order and then enlarge
individual blocks to size exactly k. Every original pair remains covered. -/
theorem fifteen_cover {k v : ℕ} (hk : 13 ≤ k) (kv : k ≤ v) (hv : v ≤ top k) :
    ∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card = k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i := by
  classical
  obtain ⟨n,hm,hc⟩ := multiplicities k hk
  let X := Σ a : Fin 20, Fin (n a)
  have pop : Fintype.card X = top k := by simpa [X] using hm
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin v) ≤ Fintype.card X by rw [pop,Fintype.card_fin]; exact hv)
  let part (j : Fin 15) := (column j).sigma fun a => (univ : Finset (Fin (n a)))
  let raw (j : Fin 15) := univ.filter fun x => f x ∈ part j
  have bound (j) : (raw j).card ≤ k := by
    have sub : (raw j).map f ⊆ part j := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact (mem_filter.mp hx).2
    have h := card_le_card sub
    rw [card_map] at h
    exact h.trans (by simpa [X,part,card_sigma] using hc j)
  have extend (j) := (raw j).exists_superset_card_eq (bound j)
    (show k ≤ Fintype.card (Fin v) by simpa using kv)
  choose B inc sz using extend
  refine ⟨B,sz,?_⟩
  intro x y _
  obtain ⟨j,hx,hy⟩ := allMeet (f x).1 (f y).1
  exact ⟨j,inc j (by simpa [X,raw,part,column,mem_sigma] using hx),
    inc j (by simpa [X,raw,part,column,mem_sigma] using hy)⟩

/-- Every order above the fourteen-block maximum through the
construction size has covering number fifteen. -/
theorem exact_strip {k v : ℕ} (hk : 13 ≤ k) (lo : target k < v) (hi : v ≤ top k) :
    IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card = k) ∧
        ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15 := by
  have kv : k ≤ v := by unfold target at lo; split at lo <;> omega
  refine ⟨fifteen_cover hk kv hi,?_⟩
  rintro b ⟨B,sz,h⟩
  by_contra! few
  exact (not_lt_of_ge ((maximum_7 (by omega : 7 ≤ k)).2 ⟨b,by omega,B,fun i => (sz i).le,h⟩)) lo

theorem exact_band {k v : ℕ} (hk : 26 ≤ k) (lo : target k < v) (hi : v ≤ 10*k/3) :
    IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card = k) ∧
        ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15 :=
  exact_strip (by omega) lo (by unfold top; split <;> omega)

theorem band_nonempty {k : ℕ} (hk : 26 ≤ k) : target k < 10*k/3 := by
  unfold target
  omega

theorem exact_49_15 :
    IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 49), (∀ i, (B i).card = 15) ∧
        ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15 :=
  exact_strip (by decide : 13 ≤ 15) (by decide) (by decide)

theorem exact_62_19 :
    IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 62), (∀ i, (B i).card = 19) ∧
        ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15 :=
  exact_strip (by decide : 13 ≤ 19) (by decide) (by decide)

theorem exact_75_23 :
    IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 75), (∀ i, (B i).card = 23) ∧
        ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15 :=
  exact_strip (by decide : 13 ≤ 23) (by decide) (by decide)

theorem exact_88_27 :
    IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 88), (∀ i, (B i).card = 27) ∧
        ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15 :=
  exact_strip (by decide : 13 ≤ 27) (by decide) (by decide)

theorem exact_295_90 :
    IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 295), (∀ i, (B i).card = 90) ∧
        ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15 :=
  exact_strip (by decide : 13 ≤ 90) (by decide) (by decide)

end Mills018.Threshold.End27
