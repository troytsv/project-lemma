import FivePackingTree

namespace CoverForty.FivePacking
open Finset Incidence SmallCore PackingSearch BranchPrice

def toCode : List Block → Nat
  | [] => 0
  | i :: tail => 2^i.val ||| toCode tail

private theorem mem_code (xs : List Block) (i : Block) : i ∈ maskRow (toCode xs) ↔ i ∈ xs := by
  induction xs with
  | nil => simp [toCode,maskRow]
  | cons j xs ih =>
    simp only [mem_maskRow,toCode,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,List.mem_cons] at ih ⊢
    simp [ih,Fin.ext_iff,eq_comm]

def reindex (f : Block → Block) (m : Nat) : Nat :=
  toCode (((List.finRange 15).filter fun i => m.testBit i.val).map f)

theorem reindex_eq (f : Block → Block) (m : Nat) : maskRow (reindex f m) = (maskRow m).image f := by
  ext i
  unfold reindex
  rw [mem_code]
  simp [Finset.mem_image]

structure Action where
  perm : Equiv.Perm Block
  fixes_base : base.map (move perm) = base

noncomputable def actionOf (f : Block → Block) (inj : Function.Injective f)
    (fix : (baseCodes.map (reindex f)).Perm baseCodes) : Action := by
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨e,?_⟩
  rw [← base_codes_eq]
  have same : rowsOfMasks (baseCodes.map (reindex f)) = rowsOfMasks baseCodes :=
    Quot.sound (fix.map maskRow)
  have fe : (fun i => e.toEmbedding i) = f := rfl
  simpa only [rowsOfMasks,Multiset.map_coe,List.map_map,Function.comp_def,reindex_eq,
    move,Finset.map_eq_image,fe] using same

abbrev Translate (w : Action) := Equiv.finsetCongr w.perm

theorem support_reindex (w : Action) (s : List ℕ) :
    support (s.map (reindex w.perm)) = (support s).map (Translate w).toEmbedding := by
  induction s with
  | nil => simp [support]
  | cons a xs ih =>
    simp only [List.map_cons,support_cons,Finset.map_insert,ih,reindex_eq,Translate]
    congr 1
    exact (Finset.map_eq_image w.perm.toEmbedding (maskRow a)).symm

def validMoves (chosen kept : List ℕ) (pick : ℕ) (moves : List (ℕ × Action)) : Prop :=
  ∀ p ∈ moves, let f := reindex p.2.perm
    f p.1 = pick ∧ chosen ⊆ chosen.map f ∧ (kept.map f) ⊆ kept ∧ (chosen.map f) ⊆ chosen

instance (chosen kept : List ℕ) (pick : ℕ) (moves : List (ℕ × Action)) :
    Decidable (validMoves chosen kept pick moves) := by unfold validMoves; infer_instance

theorem split_state {chosen kept left right : List ℕ} {pick : ℕ} {moves : List (ℕ × Action)}
    (checks : validMoves chosen kept pick moves)
    (negative : ∀ m ∈ kept, m ∈ left ∨ m ∈ moves.map Prod.fst)
    (positive : ∀ m ∈ kept, m = pick ∨ m ∈ right)
    (h : State chosen kept) : State chosen left ∨ State (pick::chosen) right := by
  classical
  let orbit := support (moves.map Prod.fst)
  have transport (t : Mask) (ht : t ∈ orbit) : ∃ e : Equiv.Perm Mask, e t = maskRow pick ∧
      (∀ F, ok F → ok (F.map e.toEmbedding)) ∧ support chosen ⊆ (support chosen).map e.toEmbedding ∧
      (support chosen ∪ support kept).map e.toEmbedding ⊆ support chosen ∪ support kept := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨target,fix,live,back⟩ := checks p hp
    refine ⟨Translate p.2,?_,fun F => fixed_base_invariant p.2.perm p.2.fixes_base F,?_,?_⟩
    · rw [← target,reindex_eq]
      exact Finset.map_eq_image _ _
    · rw [← support_reindex]
      exact support_mono fix
    · rw [Finset.map_union,← support_reindex,← support_reindex]
      exact union_subset_union (support_mono back) (support_mono live)
  rcases orbit_split transport h with no | yes
  · obtain ⟨F,valid,sub,sup,sz⟩ := no
    refine Or.inl ⟨F,valid,sub,sup.trans (union_subset_union Subset.rfl ?_),sz⟩
    intro t ht
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_sdiff.mp ht).1)
    rcases negative m hm with l | orb
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem l)
    · exact ((mem_sdiff.mp ht).2 (List.mem_toFinset.mpr (List.mem_map_of_mem orb))).elim
  · apply Or.inr
    change Possible ok (support (pick :: chosen)) (support right) 10
    rw [support_cons]
    obtain ⟨F,valid,sub,sup,sz⟩ := yes
    refine ⟨F,valid,sub,sup.trans (union_subset_union Subset.rfl ?_),sz⟩
    intro t ht
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_erase.mp ht).2)
    rcases positive m hm with eq | r
    · exact ((mem_erase.mp ht).1 (congrArg maskRow eq)).elim
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem r)

#print axioms split_state
end CoverForty.FivePacking
