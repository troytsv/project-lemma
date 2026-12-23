module

public import Lemma029.DiagApply
public import Lemma029.Branches
public import Lemma029.GrassRows

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

/- These are applications of the existing diagonal method, separate from
   the point--pair theorem and its nonrepresentation conclusion. -/
namespace Diag
open Nut19 Label
local infixl:72 " ⊠ " => Label.prod

theorem cycle107 (n : ℕ) (hn : 3 ≤ n) (o : Odd n) : ExistsNutOfOrder (107*n) :=
  cycle trip (I 2 ⊠ K 36) 107 (by unfold RuleCheck; decide +kernel) (by decide +kernel) n hn o

theorem cycle227 (n : ℕ) (hn : 3 ≤ n) (o : Odd n) : ExistsNutOfOrder (227*n) :=
  cycle (K 3) (K 8 ⊠ J 8) 227 (by unfold RuleCheck; decide +kernel) (by decide +kernel) n hn o

theorem cycle359 (n : ℕ) (hn : 3 ≤ n) (o : Odd n) : ExistsNutOfOrder (359*n) :=
  cycle (K 8 ⊠ K 28) (K 5 ⊠ o27) 359 (by unfold RuleCheck; decide +kernel) (by decide +kernel) n hn o

theorem cycle6599 (n : ℕ) (hn : 3 ≤ n) (o : Odd n) : ExistsNutOfOrder (6599*n) :=
  cycle o119 (J 5 ⊠ K 18 ⊠ K 36) 6599 (by unfold RuleCheck; decide +kernel) (by decide +kernel) n hn o

theorem cycle389 (n : ℕ) (hn : 3 ≤ n) (o : Odd n) : ExistsNutOfOrder (389*n) :=
  cycle (K 4 ⊠ K 56) (D 11 3) 389 (by unfold RuleCheck; decide +kernel) (by decide +kernel) n hn o

theorem cycle983 (n : ℕ) (hn : 3 ≤ n) (o : Odd n) : ExistsNutOfOrder (983*n) :=
  cycle (K 8 ⊠ K 66) (C 5 ⊠ D 14 2) 983 (by unfold RuleCheck; decide +kernel) (by decide +kernel) n hn o

def polar16 : Label := ⟨16,10,by
  have h := binaryReal 1
  norm_num at h ⊢
  exact h⟩

private theorem adjust {a b : ℕ} (h : ExistsNutOfOrder a) (e : a=b) : ExistsNutOfOrder b := e ▸ h

theorem order114223 : ExistsNutOfOrder 114223 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine adjust (multipliers 17 (by decide) 8 {1,2,4,8,9,13,15,16}
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (I 23 ⊠ K 25) (polar16 ⊠ polar16 ⊠ K 24) (.inl (by unfold RuleCheck; decide +kernel))) ?_
  decide +kernel

theorem order71977 : ExistsNutOfOrder 71977 := by
  let : Fact (Nat.Prime 431) := ⟨by norm_num⟩
  refine adjust (multipliers 431 (by decide) 10 {1,26,95,116,186,245,315,336,405,430}
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (K 9 ⊠ D 6 2) (K 4 ⊠ K 4 ⊠ K 2) (.inr (by unfold RuleCheck; decide +kernel))) ?_
  decide +kernel

theorem order84001 : ExistsNutOfOrder 84001 := by
  refine adjust (blocks 167 (by decide) (by decide) (I 83) (K 15 ⊠ D 8 2) (by unfold RuleCheck; decide +kernel)) ?_
  decide +kernel

theorem order98029 : ExistsNutOfOrder 98029 := by
  refine adjust (blocks 167 (by decide) (by decide) (C 83) (I 2 ⊠ K 7 ⊠ D 9 2) (by unfold RuleCheck; decide +kernel)) ?_
  decide +kernel

def polar64 : Label := ⟨64,36,by
  have h := binaryReal 2
  norm_num at h ⊢
  exact h⟩

theorem cycle479 (n : ℕ) (hn : 3 ≤ n) (o : Odd n) : ExistsNutOfOrder (479*n) :=
  cycle (K 13 ⊠ K 27) (I 2 ⊠ polar64) 479 (by unfold RuleCheck; decide +kernel) (by decide +kernel) n hn o

theorem cycle1499 (n : ℕ) (hn : 3 ≤ n) (o : Odd n) : ExistsNutOfOrder (1499*n) :=
  cyclic (K 6 ⊠ K 7 ⊠ K 32) lines155 1499 (.inr (by unfold RuleCheck; decide +kernel))
    (by decide +kernel) n hn o

def additions : List ℕ := [24289, 25483, 38413, 53821, 62809, 64963, 69689, 71977, 79993, 81493, 84001, 92263, 98029, 105181, 108733, 114181, 114223, 133249, 137281, 137789, 139651, 140513]

theorem diagonal : ∀ n ∈ additions, ExistsNutOfOrder n := by
  intro n h
  simp only [additions,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cycle107 227 (by decide) (by decide)
  · exact cycle1499 17 (by decide) (by decide)
  · exact cycle107 359 (by decide) (by decide)
  · exact cycle107 503 (by decide) (by decide)
  · exact cycle107 587 (by decide) (by decide)
  · exact cycle389 167 (by decide) (by decide)
  · exact cycle227 307 (by decide) (by decide)
  · exact order71977
  · exact cycle479 167 (by decide) (by decide)
  · exact cycle227 359 (by decide) (by decide)
  · exact order84001
  · exact cycle359 257 (by decide) (by decide)
  · exact order98029
  · exact cycle107 983 (by decide) (by decide)
  · exact cycle227 479 (by decide) (by decide)
  · exact cycle227 503 (by decide) (by decide)
  · exact order114223
  · exact cycle227 587 (by decide) (by decide)
  · exact cycle107 1283 (by decide) (by decide)
  · exact cycle227 607 (by decide) (by decide)
  · exact cycle389 359 (by decide) (by decide)
  · exact cycle227 619 (by decide) (by decide)

end Diag

end NutInc
