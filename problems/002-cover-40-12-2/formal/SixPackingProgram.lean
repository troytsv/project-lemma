import SixPackingModel
import FivePackingProgram

/-! A numeric packing certificate with a rank-five boundary rule. -/
namespace CoverForty.SixPacking

open Finset Incidence SmallCore BranchPrice PackingSearch GradedPrice
open FivePacking (support support_cons support_mono support_card_le reindex reindex_eq mask_injective)
open FivePacking (Bounds)

variable {d : ℕ} (codes : Fin d → ℕ) (target : ℕ)

inductive Reason where
  | basic (w : BadPacking)
  | triple (r s t : ℕ)

def Reason.Fails (ms : List ℕ) : Reason → Prop
  | .basic w => w.Fails ms
  | .triple r s t =>
    r ∈ ms ∧ s ∈ ms ∧ t ∈ ms ∧ s < 2^15 ∧ t < 2^15 ∧ s ≠ t ∧
      maskRank (r &&& s) = 3 ∧ maskRank (r &&& t) = 3

instance (ms : List ℕ) (w : Reason) : Decidable (w.Fails ms) := by
  cases w <;> unfold Reason.Fails <;> infer_instance

private theorem Reason.refutes {ms : List ℕ} (w : Reason) (h : w.Fails ms) :
    ¬ PrefixGood (rowsOfMasks ms) := by
  intro good
  cases w with
  | basic w => exact w.refutes h (resourceFit_of_good good)
  | triple r s t =>
    obtain ⟨hr,hs,ht,sr,tr,ne,g1,g2⟩ := h
    have mem {x : ℕ} (hx : x ∈ ms) : maskRow x ∈ (rowsOfMasks ms).toFinset := by
      simpa [rowsOfMasks] using List.mem_map_of_mem (f := maskRow) hx
    rw [maskRank_eq,maskRow_and] at g1 g2
    exact ne (mask_injective sr tr (good.2.2.1 _ (mem hr) _ (mem hs) _ (mem ht) g1 g2))

structure Conflict where
  chosen : List ℕ
  reason : Reason

def Conflict.Valid (c : Conflict) (codes : Fin d → ℕ) (s : List ℕ) : Prop :=
  c.chosen ⊆ s ∧ c.chosen.Nodup ∧ (∀ m ∈ c.chosen, m < 2^15) ∧
    c.reason.Fails (baseCodes codes ++ c.chosen)

instance (c : Conflict) (s : List ℕ) : Decidable (c.Valid codes s) := by
  unfold Conflict.Valid
  infer_instance

private theorem conflict_refutes {F : Finset Mask} {c : Conflict} {s : List ℕ}
    (h : c.Valid codes s) (real : Realized codes F) (inside : support s ⊆ F) : False := by
  have distinct := h.2.1.map_on (f := maskRow) (fun x hx y hy eq =>
    mask_injective (h.2.2.1 x hx) (h.2.2.1 y hy) eq)
  have rule := c.reason.refutes h.2.2.2
  have sub := (support_mono h.1).trans inside
  have localFit := prefixGood_mono (realized_good codes real)
    (add_le_add_right (Finset.val_le_iff.mpr sub) (base codes))
  apply rule
  have eq : rowsOfMasks (baseCodes codes ++ c.chosen) = base codes + (support c.chosen).val := by
    simp only [base,rowsOfMasks,support,List.map_append]
    rw [← List.dedup_eq_self.mpr distinct]
    simp
  exact eq.symm ▸ localFit

abbrev State (chosen live : List ℕ) := Possible (Realized codes) (support chosen) (support live) target

def prune (chosen live kept : List ℕ) (dropped : List (ℕ × Conflict)) : Prop :=
  (∀ m ∈ live, m ∈ kept ∨ m ∈ dropped.map Prod.fst) ∧
    ∀ p ∈ dropped, p.2.Valid codes (p.1 :: chosen)

instance (chosen live kept : List ℕ) (dropped : List (ℕ × Conflict)) :
    Decidable (prune codes chosen live kept dropped) := by unfold prune; infer_instance

private theorem trim {chosen live kept : List ℕ} {dropped : List (ℕ × Conflict)}
    (h : prune codes chosen live kept dropped) (possible : State codes target chosen live) : State codes target chosen kept := by
  obtain ⟨F,ok,sub,sup,sz⟩ := possible
  refine ⟨F,ok,sub,?_,sz⟩
  intro T ht
  rcases mem_union.mp (sup ht) with old | pool
  · exact mem_union_left _ old
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp pool)
  rcases h.1 m hm with yes | no
  · exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem yes))
  · obtain ⟨p,hp,eq⟩ := List.mem_map.mp no
    apply False.elim
    apply conflict_refutes codes (h.2 p hp) ok
    rw [support_cons,eq]
    exact insert_subset ht sub

structure Bin where
  points : List ℕ
  clashes : List (ℕ × ℕ × Conflict)

def Bin.Valid (s : List ℕ) (b : Bin) : Prop :=
  (∀ a ∈ b.points, ∀ d ∈ b.points, a < d → (a,d) ∈ b.clashes.map (fun e => (e.1,e.2.1))) ∧
    ∀ e ∈ b.clashes, e.2.2.Valid codes (e.1 :: e.2.1 :: s)

instance (s : List ℕ) (b : Bin) : Decidable (b.Valid codes s) := by unfold Bin.Valid; infer_instance

private theorem color_leaf {chosen live : List ℕ} (bins : List Bin)
    (cover : ∀ x ∈ live, ∃ b ∈ bins, x ∈ b.points)
    (short : chosen.length + bins.length < target) (checks : ∀ b ∈ bins, b.Valid codes chosen) :
    ¬ State codes target chosen live := by
  intro h
  let groups := (bins.map fun b => support b.points).toFinset
  have inside : support live ⊆ groups.biUnion id := by
    intro t ht
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨b,hb,mb⟩ := cover m hm
    exact mem_biUnion.mpr ⟨support b.points,List.mem_toFinset.mpr (List.mem_map_of_mem hb),
      List.mem_toFinset.mpr (List.mem_map_of_mem mb)⟩
  let test (G : Finset Mask) := ∃ F, Realized codes F ∧ G ⊆ F
  have hered (F : Finset Mask) (good : Realized codes F) (Q : Finset Mask) (le : Q ⊆ F) :
      test Q := ⟨F,good,le⟩
  have bound := packing_bin_bound (good := Realized codes) (test := test) hered h groups inside (by
    intro g hg a ha d hd ne
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have clash (i j : ℕ) (hi : i ∈ b.points) (hj : j ∈ b.points) (lt : i < j) :
        ¬ test (insert (maskRow i) (insert (maskRow j) (support chosen))) := by
      obtain ⟨e,he,eq⟩ := List.mem_map.mp ((checks b hb).1 i hi j hj lt)
      have m1 : e.1 = i := congrArg Prod.fst eq
      have m2 : e.2.1 = j := congrArg Prod.snd eq
      rw [← m1,← m2,← support_cons,← support_cons]
      rintro ⟨F,real,sub⟩
      exact conflict_refutes codes ((checks b hb).2 e he) real sub
    rcases lt_trichotomy x y with lt | eq | gt
    · exact clash x y hx hy lt
    · exact (ne (congrArg maskRow eq)).elim
    · simpa only [insert_comm (maskRow y)] using clash y x hy hx gt)
  have size : groups.card ≤ bins.length := (List.toFinset_card_le _).trans (by simp)
  exact (Nat.not_lt_of_ge (bound.trans (Nat.add_le_add (support_card_le chosen) size))) short

def actionGood (f : Block → Block) : Prop :=
  Function.Injective f ∧ ((baseCodes codes).map (reindex f)).Perm (baseCodes codes)

instance (f : Block → Block) : Decidable (actionGood codes f) := by
  unfold actionGood Function.Injective
  infer_instance

private theorem reindex_support (e : Equiv.Perm Block) (xs : List ℕ) :
    support (xs.map (reindex e)) = moveFamily e (support xs) := by
  induction xs with
  | nil => simp [support,moveFamily]
  | cons a rest ih =>
    simp only [List.map_cons,support_cons,reindex_eq,moveFamily,Finset.map_insert] at ih ⊢
    rw [ih]
    congr 1
    exact (map_eq_image e.toEmbedding (maskRow a)).symm

private theorem action_fixes {f : Block → Block} (a : actionGood codes f) :
    ∃ e : Equiv.Perm Block, (e : Block → Block) = f ∧ (base codes).map (move e) = base codes := by
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp a.1)
  refine ⟨e,rfl,?_⟩
  have same : rowsOfMasks ((baseCodes codes).map (reindex f)) = rowsOfMasks (baseCodes codes) :=
    Quot.sound (a.2.map maskRow)
  have fe : (fun i => e.toEmbedding i) = f := rfl
  simpa only [base,rowsOfMasks,Multiset.map_coe,List.map_map,Function.comp_def,reindex_eq,
    move,Finset.map_eq_image,fe] using same

def moveValid (chosen kept : List ℕ) (pick : ℕ) (m : ℕ) (f : Block → Block) : Prop :=
  reindex f m = pick ∧ chosen ⊆ chosen.map (reindex f) ∧
    chosen.map (reindex f) ⊆ chosen ∧ kept.map (reindex f) ⊆ kept

instance (chosen kept : List ℕ) (pick m : ℕ) (f : Block → Block) :
    Decidable (moveValid chosen kept pick m f) := by unfold moveValid; infer_instance

private theorem split {chosen kept left right : List ℕ} {pick : ℕ} {moves : List (ℕ × ℕ)}
    (actions : ℕ → Block → Block)
    (actions_valid : ∀ id, actionGood codes (actions id))
    (checks : ∀ entry ∈ moves, moveValid chosen kept pick entry.1 (actions entry.2))
    (negative : ∀ m ∈ kept, m ∈ left ∨ m ∈ moves.map Prod.fst)
    (positive : ∀ m ∈ kept, m = pick ∨ m ∈ right)
    (h : State codes target chosen kept) : State codes target chosen left ∨ State codes target (pick::chosen) right := by
  classical
  let orbit := support (moves.map Prod.fst)
  have transport (t : Mask) (ht : t ∈ orbit) : ∃ e : Equiv.Perm Mask, e t = maskRow pick ∧
      (∀ F, Realized codes F → Realized codes (F.map e.toEmbedding)) ∧
      support chosen ⊆ (support chosen).map e.toEmbedding ∧
      (support chosen ∪ support kept).map e.toEmbedding ⊆ support chosen ∪ support kept := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨movesTo,fix,back,live⟩ := checks p hp
    obtain ⟨e,same,baseFix⟩ := action_fixes codes (actions_valid p.2)
    refine ⟨Equiv.finsetCongr e,?_,fun F ok => stable codes ok e baseFix,?_,?_⟩
    · rw [← movesTo,← same,reindex_eq]
      exact Finset.map_eq_image _ _
    · change support chosen ⊆ moveFamily e (support chosen)
      rw [← reindex_support, same]
      exact support_mono fix
    · rw [Finset.map_union]
      change moveFamily e (support chosen) ∪ moveFamily e (support kept) ⊆ _
      rw [← reindex_support,← reindex_support,same]
      exact union_subset_union (support_mono back) (support_mono live)
  rcases orbit_split transport h with no | yes
  · obtain ⟨F,ok,sub,sup,n⟩ := no
    refine Or.inl ⟨F,ok,sub,sup.trans (union_subset_union Subset.rfl ?_),n⟩
    intro t ht
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_sdiff.mp ht).1)
    rcases negative m hm with good | bad
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem good)
    · exact ((mem_sdiff.mp ht).2 (List.mem_toFinset.mpr (List.mem_map_of_mem bad))).elim
  · apply Or.inr
    change Possible (Realized codes) (support (pick :: chosen)) (support right) target
    rw [support_cons]
    obtain ⟨F,ok,sub,sup,n⟩ := yes
    refine ⟨F,ok,sub,sup.trans (union_subset_union Subset.rfl ?_),n⟩
    intro t ht
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_erase.mp ht).2)
    rcases positive m hm with eq | r
    · exact ((mem_erase.mp ht).1 (congrArg maskRow eq)).elim
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem r)

inductive Rule where
  | count
  | color (bins : List Bin)
  | split (pick : ℕ) (moves : List (ℕ × ℕ)) (left right : ℕ)
  | boundary (leaf : ℕ)

structure Instruction where
  kept : List ℕ
  drops : List (ℕ × Conflict)
  rule : Rule

def Instruction.Valid (node : Instruction) (codes : Fin d → ℕ) (target : ℕ)
    (terminal : ℕ → List ℕ) (actions : ℕ → Block → Block) (state : ℕ → Bounds)
    (i : ℕ) : Prop :=
  let s := state i
  prune codes s.chosen s.live node.kept node.drops ∧
    match node.rule with
    | .count => s.chosen.length + node.kept.length < target
    | .color bins => (∀ x ∈ node.kept, ∃ b ∈ bins, x ∈ b.points) ∧
        s.chosen.length + bins.length < target ∧ ∀ b ∈ bins, b.Valid codes s.chosen
    | .split pick moves l r => l < i ∧ r < i ∧
        (state l).chosen = s.chosen ∧ (state r).chosen = pick :: s.chosen ∧
        (∀ m ∈ node.kept, m ∈ (state l).live ∨ m ∈ moves.map Prod.fst) ∧
        (∀ m ∈ node.kept, m = pick ∨ m ∈ (state r).live) ∧
        (∀ entry ∈ moves, moveValid s.chosen node.kept pick entry.1 (actions entry.2))
    | .boundary k => node.kept = [] ∧ s.chosen = terminal k

instance (terminal : ℕ → List ℕ) (actions : ℕ → Block → Block) (state : ℕ → Bounds)
    (i : ℕ) (node : Instruction) : Decidable (node.Valid codes target terminal actions state i) := by
  unfold Instruction.Valid
  cases node.rule <;> infer_instance

theorem program_sound {terminal : ℕ → List ℕ} (noTerminal : ∀ k, ¬ State codes target (terminal k) [])
    {n : ℕ} (actions : ℕ → Block → Block) (state : ℕ → Bounds)
    (code : ℕ → Instruction) (actions_valid : ∀ id, actionGood codes (actions id))
    (checked : ∀ i < n, (code i).Valid codes target terminal actions state i) :
    ∀ i < n, ¬ State codes target (state i).chosen (state i).live := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro small possible
    obtain ⟨shrink,rule⟩ := checked i small
    have current := trim codes target shrink possible
    cases kind : (code i).rule with
    | count =>
      rw [kind] at rule
      obtain ⟨F,_,_,sub,sz⟩ := current
      exact (Nat.not_lt_of_ge (sz.trans ((card_le_card sub).trans ((card_union_le ..).trans
        (Nat.add_le_add (support_card_le _) (support_card_le _)))))) rule
    | color bins =>
      rw [kind] at rule
      exact color_leaf codes target bins rule.1 rule.2.1 rule.2.2 current
    | split pick moves l r =>
      rw [kind] at rule
      obtain ⟨li,ri,ls,rs,left,right,move⟩ := rule
      rcases split codes target actions actions_valid move left right current with a | b
      · exact ih l li (li.trans small) (ls.symm ▸ a)
      · exact ih r ri (ri.trans small) (rs.symm ▸ b)
    | boundary k =>
      rw [kind] at rule
      exact noTerminal k (by rwa [rule.1,rule.2] at current)

#print axioms program_sound

end CoverForty.SixPacking
