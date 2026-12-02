import Pentagons
import LeeEncoding
import Mathlib.Data.Fintype.EquivFin

namespace Design16.PhysicalLee

open Finset SimpleGraph
open scoped BigOperators

abbrev Block := Finset (Fin 15)

/-- A physical balanced derived design gives fifteen distinct Lee words with mutual
distance nine. Taking all adjacent packet unions recovers the original family. -/
theorem balanced_to_lee_code (family : Finset Block)
    (hk : ∀ B ∈ family, B.card = 6)
    (hp : ∀ T : Block, T.card = 2 → (family.filter (fun B => T ⊆ B)).card = 5)
    (ht : ∀ T : Block, T.card = 3 →
      (family.filter (fun B => T ⊆ B)).card = 1 ∨
      (family.filter (fun B => T ⊆ B)).card = 2) :
    ∃ code : Fin 15 → Fin 7 → Fin 5, Function.Injective code ∧
      family = LeeEncoding.blocks (fun d x => code x d) ∧
      ∀ x y : Fin 15, x ≠ y → LeeEncoding.wordDistance (code x) (code y) = 9 := by
  classical
  let G := LeePentagons.disjointnessGraph family hk
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsize : family.card = 35 :=
    (OddDerived.two_parameters (U := univ) (by decide)
      (fun B hB => ⟨subset_univ B,hk B hB⟩) (fun T _ => hp T)).1
  have componentSize (c : G.ConnectedComponent) : c.supp.ncard = 5 :=
    LeePentagons.physical_pentagons family hk hp ht c
  have componentCount : Fintype.card G.ConnectedComponent = 7 := by
    have h := G.sum_connectedComponent_ncard_supp
    simp only [componentSize, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card,
      Fintype.card_coe, hsize] at h
    omega
  let day : Fin 7 ≃ G.ConnectedComponent := (Fintype.equivFinOfCardEq componentCount).symm
  have ideal := IdealDerived.physical_ideal_intersections family hk hp ht
  have degree : ∀ v, (G.neighborSet v).ncard = 2 :=
    LeePentagons.neighbor_count hk (fun a ha => (ideal a ha).2)
  have ordering (c : G.ConnectedComponent) :
      ∃ f : Fin 5 → ↥family, Function.Injective f ∧ Set.range f = c.supp ∧
        ∀ i j, G.Adj (f i) (f j) ↔ ShortWalk.closedNextTo i j := by
    obtain ⟨v,hv⟩ := c.nonempty_supp
    obtain ⟨n,f,_,hinj,hr,hcard,hadj⟩ := ShortWalk.component_ordering degree hv
    have hn : n = 5 := hcard.symm.trans (componentSize c)
    clear hcard
    subst n
    exact ⟨f,hinj,hr,hadj⟩
  choose ordered orderInjective orderRange orderAdj using ordering
  let P : Fin 7 → Fin 5 → Block := fun d k => (ordered (day d) k).val
  have mem (d : Fin 7) (k : Fin 5) : P d k ∈ family := (ordered (day d) k).property
  have pointComp (d : Fin 7) (k : Fin 5) : G.connectedComponentMk (ordered (day d) k) = day d := by
    apply (ConnectedComponent.mem_supp_iff (day d) _).mp
    rw [← orderRange]
    exact ⟨k,rfl⟩
  have distinct : Function.Injective (fun q : Fin 7 × Fin 5 => P q.1 q.2) := by
    rintro ⟨d,k⟩ ⟨e,l⟩ equal
    have equal' : ordered (day d) k = ordered (day e) l := Subtype.ext equal
    have hd : d = e := by
      apply day.injective
      rw [← pointComp d k, ← pointComp e l, equal']
    subst e
    have he : k = l := orderInjective _ equal'
    subst l
    rfl
  have allBlocks : (univ.image fun q : Fin 7 × Fin 5 => P q.1 q.2) = family := by
    ext B
    constructor
    · rintro h
      obtain ⟨q,_,rfl⟩ := mem_image.mp h
      exact mem q.1 q.2
    · intro h
      let v : ↥family := ⟨B,h⟩
      let d := day.symm (G.connectedComponentMk v)
      have hm : v ∈ (day d).supp := by
        rw [ConnectedComponent.mem_supp_iff]
        exact (day.apply_symm_apply _).symm
      rw [← orderRange] at hm
      obtain ⟨k,hk⟩ := hm
      exact mem_image.mpr ⟨(d,k),mem_univ _,congrArg Subtype.val hk⟩
  have next (d : Fin 7) (k : Fin 5) : Disjoint (P d k) (P d (k+1)) := by
    have h : ∀ k : Fin 5, ShortWalk.closedNextTo k (k+1) := by
      unfold ShortWalk.closedNextTo ShortWalk.nextTo
      decide
    exact (orderAdj _ _ _).2 (h k)
  have near (d : Fin 7) (k : Fin 5) : (P d k ∩ P d (k+2)).card ≤ 3 := by
    have window : ∀ k : Fin 5, k+2 ≠ k := by decide
    have hn : P d (k+2) ≠ P d k := fun h => by
      have hq : (d,k+2) = (d,k) := distinct h
      exact window k (congrArg (fun q : Fin 7 × Fin 5 => q.2) hq)
    rcases (ideal _ (mem d k)).1 _ (mem d (k+2)) hn with h | h | h <;> omega
  have pairs (x y : Fin 15) (hne : x ≠ y) :
      (((univ : Finset (Fin 7 × Fin 5)).image (fun q => P q.1 q.2)).filter
        fun B => x ∈ B ∧ y ∈ B).card = 5 := by
    rw [allBlocks]
    simpa [insert_subset_iff, singleton_subset_iff] using hp ({x,y} : Block) (by simp [hne])
  obtain ⟨code,hinj,recover,dist⟩ :=
    LeeEncoding.physical_pentagon_code P (fun d k => hk _ (mem d k)) next near distinct pairs
  refine ⟨code,hinj,?_,dist⟩
  rw [← allBlocks]
  have slotBack : ∀ k : Fin 5, 2*(3*k)=k := by decide
  ext B
  constructor
  · rintro h
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨(q.1,3*q.2),mem_univ _,?_⟩
    change LeeEncoding.block (fun d x => code x d) q.1 (3*q.2) = P q.1 q.2
    rw [← recover,slotBack]
  · rintro h
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨(q.1,2*q.2),mem_univ _,recover q.1 q.2⟩

end Design16.PhysicalLee

#print axioms Design16.PhysicalLee.balanced_to_lee_code

