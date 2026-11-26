import FivePackingConflict
import FivePackingMarkTable

namespace CoverForty.FivePacking
open Finset SmallCore PackingSearch Incidence BranchPrice

@[simp] theorem support_cons (m : ℕ) (ms : List ℕ) :
    support (m :: ms) = insert (maskRow m) (support ms) := by simp [support]

theorem support_mono {xs ys : List ℕ} (sub : xs ⊆ ys) : support xs ⊆ support ys := by
  intro t h
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (sub hm))

def conflictAt (xs : List ℕ) (c : Conflict) := c.Valid ∧ c.chosen ⊆ xs

instance (xs : List ℕ) (c : Conflict) : Decidable (conflictAt xs c) := by unfold conflictAt; infer_instance

theorem conflictAt_sound {xs : List ℕ} {c : Conflict} (h : conflictAt xs c) : ¬ ok (support xs) :=
  c.refutes h.1 (support_mono h.2)

abbrev State (chosen live : List ℕ) := Possible ok (support chosen) (support live) 10

def validatedPrune (chosen live kept : List ℕ) (dropped : List (ℕ × Conflict)) : Prop :=
  (∀ m ∈ live, m ∈ kept ∨ m ∈ dropped.map Prod.fst) ∧
  ∀ p ∈ dropped, conflictAt (p.1 :: chosen) p.2

instance (chosen live kept : List ℕ) (dropped : List (ℕ × Conflict)) :
    Decidable (validatedPrune chosen live kept dropped) := by unfold validatedPrune; infer_instance

theorem trim {chosen live kept : List ℕ} {dropped : List (ℕ × Conflict)}
    (h : validatedPrune chosen live kept dropped) (possible : State chosen live) : State chosen kept := by
  apply restrict_live (good := ok) (test := ok) (fixed_base_hereditary base) _ possible
  intro t mem
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  rcases h.1 m hm with yes | no
  · exact Or.inl (List.mem_toFinset.mpr (List.mem_map_of_mem yes))
  · obtain ⟨p,hp,eq⟩ := List.mem_map.mp no
    exact Or.inr (by simpa only [support_cons,eq] using conflictAt_sound (h.2 p hp))

theorem support_card_le (ms : List ℕ) : (support ms).card ≤ ms.length :=
  (List.toFinset_card_le (l := ms.map maskRow)).trans (by simp)

theorem count_leaf {s l : List ℕ} (short : s.length + l.length < 10) : ¬ State s l := by
  rintro ⟨F,_,_,sub,sz⟩
  exact (Nat.not_lt_of_ge (sz.trans ((card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (support_card_le s) (support_card_le l)))))) short

structure Bin where
  points : List ℕ
  clashes : List (ℕ × ℕ × Conflict)

def Bin.Valid (s : List ℕ) (b : Bin) : Prop :=
  (∀ a ∈ b.points, ∀ d ∈ b.points, a < d → (a,d) ∈ b.clashes.map (fun e => (e.1,e.2.1))) ∧
  ∀ e ∈ b.clashes, conflictAt (e.1 :: e.2.1 :: s) e.2.2

instance (s : List ℕ) (b : Bin) : Decidable (b.Valid s) := by unfold Bin.Valid; infer_instance

theorem color_leaf {chosen live : List ℕ} (bins : List Bin)
    (cover : ∀ x ∈ live, ∃ b ∈ bins, x ∈ b.points)
    (short : chosen.length + bins.length < 10) (checks : ∀ b ∈ bins, b.Valid chosen) :
    ¬ State chosen live := by
  intro h
  let gs := (bins.map fun b => support b.points).toFinset
  have inside : support live ⊆ gs.biUnion id := by
    intro t ht
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨b,hb,mb⟩ := cover m hm
    exact mem_biUnion.mpr ⟨support b.points,List.mem_toFinset.mpr (List.mem_map_of_mem hb),
      List.mem_toFinset.mpr (List.mem_map_of_mem mb)⟩
  have bound := packing_bin_bound (good := ok) (test := ok) (fixed_base_hereditary base) h gs inside (by
    intro g hg a ha d hd ne
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have clash (i j : ℕ) (hi : i ∈ b.points) (hj : j ∈ b.points) (lt : i < j) :
        ¬ ok (insert (maskRow i) (insert (maskRow j) (support chosen))) := by
      obtain ⟨e,he,eq⟩ := List.mem_map.mp ((checks b hb).1 i hi j hj lt)
      have m1 : e.1 = i := congrArg Prod.fst eq
      have m2 : e.2.1 = j := congrArg Prod.snd eq
      rw [← m1,← m2,← support_cons,← support_cons]
      exact conflictAt_sound ((checks b hb).2 e he)
    rcases lt_trichotomy x y with lt | eq | gt
    · exact clash x y hx hy lt
    · exact (ne (congrArg maskRow eq)).elim
    · simpa only [insert_comm (maskRow y)] using clash y x hy hx gt)
  have gsize : gs.card ≤ bins.length := (List.toFinset_card_le (l := bins.map fun b => support b.points)).trans (by simp)
  exact (Nat.not_lt_of_ge (bound.trans (Nat.add_le_add (support_card_le chosen) gsize))) short

#print axioms color_leaf
end CoverForty.FivePacking
