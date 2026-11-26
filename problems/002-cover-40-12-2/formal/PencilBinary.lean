import Mathlib.Tactic

namespace CoverForty.PencilBinary
open Finset

abbrev Word := Fin 4 → Bool
abbrev Pattern := Bool × Bool

def complement : Word ≃ Word where
  toFun w i := !w i
  invFun w i := !w i
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

private theorem bool_ne_not (a : Bool) : a ≠ !a := by cases a <;> decide

theorem complement_ne (w : Word) : w ≠ complement w :=
  fun eq => bool_ne_not (w 0) (congrFun eq 0)

def Agree (u v : Word) : Prop := ∃ i, u i = v i

def PairwiseAgree (W : Finset Word) : Prop :=
  ∀ ⦃u⦄, u ∈ W → ∀ ⦃v⦄, v ∈ W → u ≠ v → Agree u v

theorem disjoint_complements (W : Finset Word)
    (agree : PairwiseAgree W) : Disjoint W (W.map complement.toEmbedding) := by
  apply disjoint_left.mpr
  intro u hu hc
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hc
  obtain ⟨i,eq⟩ := agree hv hu (complement_ne v)
  exact bool_ne_not (v i) eq

/-- Eight pairwise-agreeing binary words select one member of each
complementary pair. -/
theorem complement_transversal (W : Finset Word) (agree : PairwiseAgree W)
    (eight : 8 ≤ W.card) :
    W.card = 8 ∧ ∀ w, w ∈ W ↔ complement w ∉ W := by
  have dis := disjoint_complements W agree
  have total := card_union_of_disjoint dis
  rw [card_map] at total
  have cardAll : (univ : Finset Word).card = 16 := by simp [Word]
  have bound := card_le_card (subset_univ (W ∪ W.map complement.toEmbedding))
  rw [cardAll] at bound
  have eight' : W.card = 8 := by omega
  have full : W ∪ W.map complement.toEmbedding = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by omega)
  refine ⟨eight',fun w => ⟨?_,?_⟩⟩
  · intro hw hv
    have h : w ∈ W.map complement.toEmbedding := by
      refine mem_map.mpr ⟨complement w,hv,?_⟩
      funext i
      simp [complement]
    exact disjoint_left.mp dis hw h
  · intro hc
    have hm : w ∈ W ∪ W.map complement.toEmbedding := full ▸ mem_univ w
    rcases mem_union.mp hm with h | h
    · exact h
    · obtain ⟨v,hv,eq⟩ := mem_map.mp h
      have same : v = complement w := by
        funext i
        have e := congrFun eq i
        simpa [complement] using congrArg (!·) e
      exact False.elim (hc (same ▸ hv))

/-- Exactly one of the two prescribed bits matches the word. -/
def MatchesOne (i j : Fin 4) (a b : Bool) (w : Word) : Prop :=
  (w i = a) ≠ (w j = b)

instance (i j : Fin 4) (a b : Bool) (w : Word) : Decidable (MatchesOne i j a b w) := by
  unfold MatchesOne
  infer_instance

private theorem matches_complement (i j : Fin 4) (a b : Bool) (w : Word)
    (h : MatchesOne i j a b w) : MatchesOne i j a b (complement w) := by
  cases e : w i <;> cases f : w j <;> cases a <;> cases b <;>
    simp [MatchesOne,complement,e,f] at *

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matches_card :
    ∀ (i j : Fin 4), i ≠ j → ∀ (a b : Bool),
      ((univ : Finset Word).filter (MatchesOne i j a b)).card = 8 := by
  decide +kernel

theorem one_match_bound (W : Finset Word) (agree : PairwiseAgree W)
    {i j : Fin 4} (different : i ≠ j) {a b : Bool}
    (one : ∀ w ∈ W, MatchesOne i j a b w) : W.card ≤ 4 := by
  let A := (univ : Finset Word).filter (MatchesOne i j a b)
  have contained : W ∪ W.map complement.toEmbedding ⊆ A := by
    intro w hw
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hw with h | h
    · exact one _ h
    · obtain ⟨v,hv,rfl⟩ := mem_map.mp h
      exact matches_complement i j a b v (one v hv)
  have le := card_le_card contained
  have c : A.card = 8 := matches_card i j different a b
  rw [card_union_of_disjoint (disjoint_complements W agree),card_map,c] at le
  omega

def project (i j : Fin 4) (w : Word) : Pattern := (w i,w j)

def complementPattern : Pattern ≃ Pattern where
  toFun p := (!p.1,!p.2)
  invFun p := (!p.1,!p.2)
  left_inv p := by cases p; simp
  right_inv p := by cases p; simp

/-- The complement of any valid high projection cannot appear among the
low projections. -/
theorem disjoint_projection_complements (W : Finset Word) (H : Finset Pattern)
    {i j : Fin 4} (hits : ∀ w ∈ W, ∀ p ∈ H, w i = p.1 ∨ w j = p.2) :
    Disjoint (W.image (project i j)) (H.map complementPattern.toEmbedding) := by
  apply disjoint_left.mpr
  intro t ht hT
  obtain ⟨w,hw,eq⟩ := mem_image.mp ht
  obtain ⟨p,hp,comp⟩ := mem_map.mp hT
  have same : project i j w = complementPattern p := eq.trans comp.symm
  have fi : w i = !p.1 := congrArg Prod.fst same
  have fj : w j = !p.2 := congrArg Prod.snd same
  rcases hits w hw p hp with a | b
  · exact bool_ne_not p.1 (a.symm.trans fi)
  · exact bool_ne_not p.2 (b.symm.trans fj)

theorem two_high_patterns_bound (W : Finset Word) (H : Finset Pattern)
    {i j : Fin 4} (two : 2 ≤ H.card)
    (hits : ∀ w ∈ W, ∀ p ∈ H, w i = p.1 ∨ w j = p.2) :
    (W.image (project i j)).card ≤ 2 := by
  have le := card_le_card (subset_univ (W.image (project i j) ∪ H.map complementPattern.toEmbedding))
  rw [card_union_of_disjoint (disjoint_projection_complements W H hits),card_map] at le
  have size : (univ : Finset Pattern).card = 4 := by simp [Pattern]
  omega

/-- Two valid high projections on each of two pairs covering all four
coordinates force at most four low words. -/
theorem two_pair_bound (W : Finset Word) (A B : Finset Pattern)
    {i j k l : Fin 4} (covers : ∀ n : Fin 4, n = i ∨ n = j ∨ n = k ∨ n = l)
    (aTwo : 2 ≤ A.card) (bTwo : 2 ≤ B.card)
    (aHits : ∀ w ∈ W, ∀ p ∈ A, w i = p.1 ∨ w j = p.2)
    (bHits : ∀ w ∈ W, ∀ p ∈ B, w k = p.1 ∨ w l = p.2) : W.card ≤ 4 := by
  let both (w : Word) := (project i j w,project k l w)
  have inj : Function.Injective both := by
    intro u v he
    have a := congrArg Prod.fst he
    have b := congrArg Prod.snd he
    funext n
    rcases covers n with rfl | rfl | rfl | rfl
    · exact congrArg Prod.fst a
    · exact congrArg Prod.snd a
    · exact congrArg Prod.fst b
    · exact congrArg Prod.snd b
  have sub : W.image both ⊆ (W.image (project i j)) ×ˢ (W.image (project k l)) := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨mem_image_of_mem _ hw,mem_image_of_mem _ hw⟩
  have size := card_le_card sub
  rw [card_image_of_injective _ inj,card_product] at size
  exact size.trans (Nat.mul_le_mul (two_high_patterns_bound W A aTwo aHits)
    (two_high_patterns_bound W B bTwo bHits))

#print axioms complement_transversal
#print axioms one_match_bound
#print axioms two_pair_bound
end CoverForty.PencilBinary
