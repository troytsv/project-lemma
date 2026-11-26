import Mathlib.Tactic

/-! Fifteen-block upper witnesses at scale three and every scale at least
five, constructed from the common supports in family/common-support.json. -/
namespace CoverForty.Family
open Finset
abbrev T := Fin 20
abbrev B := Fin 15
def masks : Array Nat := #[ 0x0191, 0x0456, 0x0536, 0x088c, 0x0e01, 0x1218, 0x1922, 0x1941, 0x1948, 0x1960, 0x202b, 0x2304, 0x3480, 0x3940, 0x42e0, 0x4508, 0x4a82, 0x5005, 0x5282, 0x6810 ]
def useType (a : T) (j : B) : Bool := (masks[a.val]!).testBit j.val
def q3 (a : T) : Nat := (#[ 2, 3, 0, 2, 2, 2, 1, 0, 0, 2, 3, 2, 2, 0, 3, 2, 0, 2, 0, 2 ] : Array Nat)[a.val]!
def q5 (a : T) : Nat := (#[ 3, 6, 0, 3, 3, 3, 3, 0, 1, 1, 5, 3, 3, 1, 6, 3, 0, 3, 0, 3 ] : Array Nat)[a.val]!
def q7 (a : T) : Nat := (#[ 4, 8, 1, 4, 4, 4, 2, 1, 1, 3, 8, 4, 4, 1, 7, 4, 1, 4, 1, 4 ] : Array Nat)[a.val]!

def Fits (q : T → Nat) (s : Nat) : Prop :=
  (∑ a, q a) = 10*s ∧ ∀ j : B, (∑ a ∈ univ.filter (fun a => useType a j), q a) ≤ 3*s

theorem support : ∀ a b : T, ∃ j : B, useType a j = true ∧ useType b j = true := by decide
theorem seed3 : Fits q3 3 := by unfold Fits; decide
theorem seed5 : Fits q5 5 := by unfold Fits; decide
theorem seed7 : Fits q7 7 := by unfold Fits; decide

theorem add {p q : T → Nat} {s t : Nat} (hp : Fits p s) (hq : Fits q t) :
    Fits (fun a => p a + q a) (s+t) := by
  obtain ⟨sp,cp⟩ := hp
  obtain ⟨sq,cq⟩ := hq
  refine ⟨by rw [sum_add_distrib,sp,sq]; omega, ?_⟩
  intro j
  rw [sum_add_distrib]
  have := cp j
  have := cq j
  omega

theorem weights (s : ℕ) (h : s=3 ∨ 5≤s) : ∃ q, Fits q s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases h with rfl | hs
    · exact ⟨_,seed3⟩
    by_cases h5 : s = 5
    · subst s; exact ⟨_,seed5⟩
    by_cases h6 : s = 6
    · subst s; exact ⟨_,add seed3 seed3⟩
    by_cases h7 : s = 7
    · subst s; exact ⟨_,seed7⟩
    obtain ⟨p,hp⟩ := ih (s-3) (by omega) (Or.inr (by omega))
    have eq : s-3+3 = s := by omega
    exact ⟨_,eq ▸ add hp seed3⟩

theorem fifteen_block_upper (s : ℕ) (hs : s=3 ∨ 5≤s) :
    ∃ blocks : B → Finset (Fin (10*s)), (∀ j, (blocks j).card = 3*s) ∧
      ∀ x y, x ≠ y → ∃ j, x ∈ blocks j ∧ y ∈ blocks j := by
  classical
  obtain ⟨q,hq,cap⟩ := weights s hs
  let X := Σ a : T, Fin (q a)
  have hc : Fintype.card X = 10*s := by simpa [X] using hq
  let eqv : X ≃ Fin (10*s) := Fintype.equivFinOfCardEq hc
  let part (j : B) : Finset (Σ a : T, Fin (q a)) := (univ.filter (fun a : T => useType a j)).sigma (fun _ => univ)
  let raw (j : B) := (part j).map eqv.toEmbedding
  have bound (j : B) : (raw j).card ≤ 3*s := by
    simpa [raw,part,X,Finset.card_sigma] using cap j
  have extend (j : B) := (raw j).exists_superset_card_eq (bound j)
    (show 3*s ≤ Fintype.card (Fin (10*s)) by simp; omega)
  choose blocks contains sz using extend
  refine ⟨blocks,sz,?_⟩
  intro x y _
  obtain ⟨j,hx,hy⟩ := support (eqv.symm x).1 (eqv.symm y).1
  refine ⟨j,contains j ?_,contains j ?_⟩
  · apply mem_map.mpr
    exact ⟨eqv.symm x, by simpa [part,X,Finset.mem_sigma] using hx, eqv.apply_symm_apply x⟩
  · apply mem_map.mpr
    exact ⟨eqv.symm y, by simpa [part,X,Finset.mem_sigma] using hy, eqv.apply_symm_apply y⟩

#print axioms fifteen_block_upper
end CoverForty.Family
