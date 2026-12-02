import NormalizedPath
import NoSeven

namespace Design16.LeePentagons

open Finset SimpleGraph
abbrev Block := Finset (Fin 15)

/-- Graph vertices are the members of the derived design. -/
def disjointnessGraph (family : Finset Block) (hk : ∀ b ∈ family, b.card = 6) :
    SimpleGraph ↥family where
  Adj a b := Disjoint a.val b.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by
    have empty : a.val = ∅ := disjoint_self.mp h
    have size := hk a.val a.property
    rw [empty] at size
    simp at size⟩

theorem neighbor_count {family : Finset Block} (hk : ∀ b ∈ family, b.card = 6)
    (h : ∀ a ∈ family, (family.filter (fun b => Disjoint a b)).card = 2)
    (a : ↥family) : ((disjointnessGraph family hk).neighborSet a).ncard = 2 := by
  classical
  let neighbors := (disjointnessGraph family hk).neighborSet a
  let matched := family.filter (fun b => Disjoint a.val b)
  let e : ↥neighbors ≃ ↥matched :=
    { toFun := fun b => ⟨b.val.val, Finset.mem_filter.mpr ⟨b.val.property,b.property⟩⟩
      invFun := fun b => ⟨⟨b.val,(Finset.mem_filter.mp b.property).1⟩,
        (Finset.mem_filter.mp b.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fintype ↥neighbors := Fintype.ofFinite _
  change neighbors.ncard = 2
  rw [← Set.fintypeCard_eq_ncard, Fintype.card_congr e, Fintype.card_coe]
  exact h a.val a.property

private theorem relabel_count (family : Finset Block) (e : Equiv.Perm (Fin 15)) (T : Block) :
    ((family.map (Equiv.finsetCongr e).toEmbedding).filter (fun b => T ⊆ b)).card =
      (family.filter (fun b => T.map e.symm.toEmbedding ⊆ b)).card := by
  have hq : (T.map e.symm.toEmbedding).map e.toEmbedding = T :=
    (Equiv.finsetCongr e).apply_symm_apply T
  rw [Finset.filter_map]
  rw [Finset.card_map]
  congr 1
  ext b
  simp only [Finset.mem_filter, Function.comp_apply, Equiv.toEmbedding_apply, Equiv.finsetCongr_apply]
  rw [← Finset.map_subset_map (f := e.toEmbedding) (s₁ := T.map e.symm.toEmbedding), hq]

private theorem relabel_excludes_open {family : Finset Block}
    (hk : ∀ b ∈ family, b.card = 6)
    (hp : ∀ T : Block, T.card = 2 → (family.filter (fun b => T ⊆ b)).card = 5)
    (ht : ∀ T : Block, T.card = 3 →
      (family.filter (fun b => T ⊆ b)).card = 1 ∨ (family.filter (fun b => T ⊆ b)).card = 2)
    (P : Fin 7 → Block) (hmem : ∀ i, P i ∈ family)
    (e : Equiv.Perm (Fin 15))
    (he : ∀ i, (P i).map e.symm.toEmbedding = NormalizedPath.blocks7 i) : False := by
  classical
  apply LeePrefix.no_literal_path (family.map (Equiv.finsetCongr e.symm).toEmbedding)
  · intro b hb
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hb
    simpa [Equiv.finsetCongr_apply] using hk d hd
  · intro T hT
    rw [relabel_count]
    exact hp _ (by simpa using hT)
  · intro T hT
    rw [relabel_count]
    exact ht _ (by simpa using hT)
  · intro b hb
    have each : ∀ i : Fin 7, NormalizedPath.blocks7 i ∈
        family.map (Equiv.finsetCongr e.symm).toEmbedding := by
      intro i
      rw [← he]
      exact Finset.mem_map.mpr ⟨P i, hmem i, rfl⟩
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact each 0
    · exact each 1
    · exact each 2
    · exact each 3
    · exact each 4
    · exact each 5
    · exact each 6

theorem physical_pentagons (family : Finset Block)
    (hk : ∀ b ∈ family, b.card = 6)
    (hp : ∀ T : Block, T.card = 2 → (family.filter (fun b => T ⊆ b)).card = 5)
    (ht : ∀ T : Block, T.card = 3 →
      (family.filter (fun b => T ⊆ b)).card = 1 ∨ (family.filter (fun b => T ⊆ b)).card = 2) :
    ∀ c : (disjointnessGraph family hk).ConnectedComponent, c.supp.ncard = 5 := by
  classical
  have ideals := IdealDerived.physical_ideal_intersections family hk hp ht
  have triple := (CycleBridge.physical_cycle_bridge family hk hp ht).2.2
  have degree := neighbor_count hk (fun a ha => (ideals a ha).2)
  have transfer {n : ℕ} (f : Fin n → ↥family) (inj : Function.Injective f) :
      Function.Injective (fun i => (f i).val) ∧
      (∀ i, (f i).val.card = 6) ∧
      (∀ i j, i ≠ j →
        ((f i).val ∩ (f j).val).card = 0 ∨ ((f i).val ∩ (f j).val).card = 2 ∨
        ((f i).val ∩ (f j).val).card = 3) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        ((f i).val ∩ (f j).val ∩ (f k).val).card ≤ 2) := by
    have iv : Function.Injective (fun i => (f i).val) := Subtype.val_injective.comp inj
    refine ⟨iv, fun i => hk _ (f i).property, ?_, ?_⟩
    · intro i j hn
      exact (ideals _ (f i).property).1 _ (f j).property (fun h => hn (iv h.symm))
    · intro i j k hij hik hjk
      exact triple _ (f i).property _ (f j).property _ (f k).property
        (fun h => hij (iv h)) (fun h => hik (iv h)) (fun h => hjk (iv h))
  intro c
  by_contra hn
  obtain ⟨v,hv⟩ := c.nonempty_supp
  rcases ShortWalk.short_obstruction degree hv hn with
      ⟨n,f,nlen,inj,_,adj⟩ | ⟨f,inj,_,adj⟩
  · obtain ⟨hi,hs,hp,ht⟩ := transfer f inj
    have isFive := NormalizedPath.closed_length_five (by omega) (by omega)
      (fun i => (f i).val) hi hs adj hp ht
    omega
  · obtain ⟨hi,hs,hp',ht'⟩ := transfer f inj
    obtain ⟨e,he⟩ := NormalizedPath.open_seven (fun i => (f i).val) hi hs adj hp' ht'
    exact relabel_excludes_open hk hp ht _ (fun i => (f i).property) e he

end Design16.LeePentagons


