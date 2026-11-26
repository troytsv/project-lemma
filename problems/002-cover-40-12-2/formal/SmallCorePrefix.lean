import HighClasses

/-! Physical singleton completions satisfy the masked search bounds. -/
namespace CoverForty.SmallCore

open Finset Incidence

abbrev Mask := Finset Block
abbrev Prefix := Multiset Mask

def prefixRows (B : Blocks) (P : Finset Point) : Prefix := P.val.map (row B)

def prefixLoad (P : Prefix) (i : Block) : ℕ :=
  (P.filter fun T => i ∈ T).card

def prefixCharge (P : Prefix) (T : Mask) : ℕ :=
  (P.map (rowExcess T)).sum

def protectedRoom (P : Prefix) (T : Mask) : ℕ := 8 - prefixCharge P T

/-- A prefix keeps physical multiplicities. The continuation has singleton masks. -/
structure Admissible (P : Prefix) (F : Finset Mask) : Prop where
  rank_four : ∀ T ∈ F, T.card = 4
  fresh : ∀ T ∈ F, T ∉ P
  hits_prefix : ∀ T ∈ P, ∀ S ∈ F, (T ∩ S).Nonempty
  hits_future : ∀ T ∈ F, ∀ S ∈ F, (T ∩ S).Nonempty
  protected_budget : ∀ T ∈ P, (∑ S ∈ F, rowExcess T S) ≤ protectedRoom P T
  self_budget : ∀ T ∈ F, prefixCharge P T + (∑ S ∈ F, rowExcess T S) ≤ 8
  coordinate : ∀ i, prefixLoad P i + (F.filter fun S => i ∈ S).card ≤ 12

private theorem low_charge {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {x : Point} (hx : x ∈ low B) :
    (∑ y : Point, excess B x y) ≤ 8 := by
  have hr := (mem_filter.mp hx).2
  have budget := row_budget cap cov x
  rw [← sum_erase_add (s := (univ : Finset Point)) (f := excess B x) (mem_univ x)]
  have self : excess B x x = 3 := by
    change (row B x).card = 4 at hr
    simp [excess,hits,hr]
  omega

private theorem prefixCharge_eq (B : Blocks) (P : Finset Point) (T : Mask) :
    prefixCharge (prefixRows B P) T = ∑ x ∈ P, rowExcess T (row B x) := by
  rw [prefixCharge,prefixRows,Multiset.map_map]
  rfl

private theorem prefixLoad_eq (B : Blocks) (P : Finset Point) (i : Block) :
    prefixLoad (prefixRows B P) i = (P.filter fun x => i ∈ row B x).card := by
  rw [prefixLoad,prefixRows,Multiset.filter_map,Multiset.card_map]
  rfl

theorem physical_admissible {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {P K : Finset Point} (pLow : P ⊆ low B) (kLow : K ⊆ low B)
    (separated : Disjoint P K) (unique : ∀ x ∈ K, ∀ y, row B y = row B x → y = x) :
    Admissible (prefixRows B P) (K.image (row B)) ∧ (K.image (row B)).card = K.card := by
  have inj : Set.InjOn (row B) (K : Set Point) := fun x hx y _ eq =>
    (unique x hx y eq.symm).symm
  have lowBound (x : Point) (hx : x ∈ low B) :
      prefixCharge (prefixRows B P) (row B x) +
        (∑ T ∈ K.image (row B), rowExcess (row B x) T) ≤ 8 := by
    rw [prefixCharge_eq,sum_image (by exact inj)]
    simpa only [← sum_union separated,rowExcess,excess,hits] using
      (sum_le_sum_of_subset (f := excess B x) (subset_univ (P ∪ K))).trans
        (low_charge cap cov hx)
  have phys {T : Mask} (h : T ∈ prefixRows B P) : ∃ x ∈ P, row B x = T := by
    simpa only [prefixRows,Multiset.mem_map,mem_val] using h
  have hit (x y : Point) : (row B x ∩ row B y).Nonempty :=
    card_pos.mp (positive_hits cov x y)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,card_image_of_injOn inj⟩
  · intro T ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp (kLow hx)).2
  · intro T ht old
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨y,hy,eq⟩ := phys old
    exact disjoint_left.mp separated hy ((unique x hx y eq).symm ▸ hx)
  · intro T ht S hs
    obtain ⟨x,_,rfl⟩ := phys ht
    obtain ⟨y,_,rfl⟩ := mem_image.mp hs
    exact hit x y
  · intro T ht S hs
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    obtain ⟨y,_,rfl⟩ := mem_image.mp hs
    exact hit x y
  · intro T ht
    obtain ⟨x,hx,rfl⟩ := phys ht
    have b := lowBound x (pLow hx)
    exact Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using b)
  · intro T ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact lowBound x (kLow hx)
  · intro i
    have eq : ((K.image (row B)).filter fun T => i ∈ T).card =
        (K.filter fun x => i ∈ row B x).card := by
      rw [card_filter (fun T => i ∈ T) (K.image (row B)),sum_image (by exact inj)]
      exact (card_filter (fun x => i ∈ row B x) K).symm
    rw [prefixLoad_eq,eq]
    rw [← card_union_of_disjoint (separated.mono (filter_subset _ _) (filter_subset _ _))]
    apply (card_le_card ?_).trans (cap i)
    intro x hx
    rcases mem_union.mp hx with hp | hk
    · simpa [row] using (mem_filter.mp hp).2
    · simpa [row] using (mem_filter.mp hk).2

/-- Incompatible bins can contain at most one member of an admissible continuation. -/
theorem bins_prune {I : Type*} [DecidableEq I] {F : Finset Mask}
    (bins : Finset I) (group : I → Finset Mask)
    (cover : F ⊆ bins.biUnion group)
    (incompatible : ∀ i ∈ bins, ∀ S ∈ F ∩ group i, ∀ T ∈ F ∩ group i, S = T) :
    F.card ≤ bins.card := by
  classical
  have subset : F ⊆ bins.biUnion (fun i => F ∩ group i) := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp (cover hx)
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hx,hx'⟩⟩
  simpa using (card_le_card subset).trans
    (card_biUnion_le_card_mul bins (fun i => F ∩ group i) 1
      (fun i hi => card_le_one.mpr (incompatible i hi)))

/-- A protected row can pay for only as many non-unit completions as its room allows. -/
theorem availability_prune {P : Prefix} {F pool : Finset Mask} (h : Admissible P F)
    (sub : F ⊆ pool) {T : Mask} (t : T ∈ P) :
    F.card ≤ (pool.filter fun S => (T ∩ S).card = 1).card + protectedRoom P T := by
  classical
  let U := F.filter fun S => (T ∩ S).card = 1
  let E := F.filter fun S => (T ∩ S).card ≠ 1
  have split : U.card + E.card = F.card := card_filter_add_card_filter_not
    (fun S => (T ∩ S).card = 1)
  have unit : U.card ≤ (pool.filter fun S => (T ∩ S).card = 1).card :=
    card_le_card (filter_subset_filter _ sub)
  have nonunit : E.card ≤ ∑ S ∈ E, rowExcess T S := by
    simpa using (sum_le_sum (s := E) (f := fun _ => (1 : ℕ)) (g := rowExcess T) (fun S hs => by
      have pos := card_pos.mpr (h.hits_prefix T t S (mem_filter.mp hs).1)
      have ne := (mem_filter.mp hs).2
      unfold rowExcess
      omega))
  have upper := (sum_le_sum_of_subset (f := rowExcess T)
    (filter_subset (fun S => (T ∩ S).card ≠ 1) F)).trans
    (h.protected_budget T t)
  change (∑ S ∈ E, rowExcess T S) ≤ _ at upper
  omega

/-- These pair tests use only the masked prefix and its remaining capacities. -/
def incompatible (P : Prefix) (S T : Mask) : Prop :=
  Disjoint S T ∨
  5 < prefixCharge P S + rowExcess S T ∨
  5 < prefixCharge P T + rowExcess T S ∨
  (∃ i ∈ S ∩ T, 12 < prefixLoad P i + 2) ∨
  ∃ R ∈ P.toFinset, protectedRoom P R < rowExcess R S + rowExcess R T

instance (P : Prefix) (S T : Mask) : Decidable (incompatible P S T) := by
  unfold incompatible
  infer_instance

theorem incompatible_sound {P : Prefix} {F : Finset Mask} (a : Admissible P F)
    {S T : Mask} (hs : S ∈ F) (ht : T ∈ F) (test : incompatible P S T) : S = T := by
  classical
  by_contra ne
  have pairs : ({S,T} : Finset Mask) ⊆ F := insert_subset hs (singleton_subset_iff.mpr ht)
  have ps (R : Mask) : rowExcess R S + rowExcess R T ≤ ∑ U ∈ F, rowExcess R U := by
    simpa [ne] using sum_le_sum_of_subset (f := rowExcess R) pairs
  have self (R : Mask) (hr : R ∈ F) : rowExcess R R = 3 := by
    simp [rowExcess,a.rank_four R hr]
  rcases test with dis | left | right | ⟨i,hi,room⟩ | ⟨R,hr,room⟩
  · obtain ⟨i,hi⟩ := a.hits_future S hs T ht
    exact disjoint_left.mp dis (mem_inter.mp hi).1 (mem_inter.mp hi).2
  · have budget := a.self_budget S hs
    have spent := ps S
    rw [self S hs] at spent
    omega
  · have budget := a.self_budget T ht
    have spent := ps T
    rw [self T ht] at spent
    omega
  · have sub : ({S,T} : Finset Mask) ⊆ F.filter (fun R => i ∈ R) :=
      insert_subset (mem_filter.mpr ⟨hs,(mem_inter.mp hi).1⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht,(mem_inter.mp hi).2⟩))
    have load := card_le_card sub
    have capacity := a.coordinate i
    rw [show ({S,T} : Finset Mask).card = 2 by simp [ne]] at load
    omega
  · exact (ps R).not_gt (room.trans_le' (a.protected_budget R (Multiset.mem_toFinset.mp hr)))

def tripleMatching (F : Finset Mask) : Prop :=
  ∀ R ∈ F, ∀ S ∈ F, ∀ T ∈ F, (R ∩ S).card = 3 → (R ∩ T).card = 3 → S = T

instance (F : Finset Mask) : Decidable (tripleMatching F) := by
  unfold tripleMatching
  infer_instance

def tripleIncompatible (P : Prefix) (S T : Mask) : Prop :=
  (∃ R ∈ P.toFinset, (R ∩ S).card = 3 ∧ (R ∩ T).card = 3) ∨
  ((S ∩ T).card = 3 ∧ ∃ R ∈ P.toFinset, (S ∩ R).card = 3 ∨ (T ∩ R).card = 3)

instance (P : Prefix) (S T : Mask) : Decidable (tripleIncompatible P S T) := by
  unfold tripleIncompatible
  infer_instance

theorem tripleIncompatible_sound {P : Prefix} {F : Finset Mask} (a : Admissible P F)
    (matching : tripleMatching (P.toFinset ∪ F)) {S T : Mask}
    (hs : S ∈ F) (ht : T ∈ F) (test : tripleIncompatible P S T) : S = T := by
  have sAll := mem_union_right P.toFinset hs
  have tAll := mem_union_right P.toFinset ht
  rcases test with ⟨R,hr,hS,hT⟩ | ⟨st,R,hr,hS | hT⟩
  · exact matching R (mem_union_left _ hr) S sAll T tAll hS hT
  · have eq := matching S sAll R (mem_union_left _ hr) T tAll hS st
    exact False.elim (a.fresh T ht (eq ▸ Multiset.mem_toFinset.mp hr))
  · have eq := matching T tAll R (mem_union_left _ hr) S sAll hT (by simpa [inter_comm] using st)
    exact False.elim (a.fresh S hs (eq ▸ Multiset.mem_toFinset.mp hr))

theorem physical_matching {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {P K : Finset Point} (pLow : P ⊆ low B) (kLow : K ⊆ low B) :
    tripleMatching ((prefixRows B P).toFinset ∪ K.image (row B)) := by
  have realization (T : Mask) (ht : T ∈ (prefixRows B P).toFinset ∪ K.image (row B)) :
      ∃ x ∈ low B, row B x = T := by
    rcases mem_union.mp ht with hp | hk
    · have m : T ∈ prefixRows B P := Multiset.mem_toFinset.mp hp
      obtain ⟨x,hx,eq⟩ : ∃ x ∈ P, row B x = T := by
        simpa only [prefixRows,Multiset.mem_map,mem_val] using m
      exact ⟨x,pLow hx,eq⟩
    · obtain ⟨x,hx,eq⟩ := mem_image.mp hk
      exact ⟨x,kLow hx,eq⟩
  intro R hr S hs T ht interS interT
  obtain ⟨r,rl,rfl⟩ := realization R hr
  obtain ⟨s,sl,rfl⟩ := realization S hs
  obtain ⟨t,tl,rfl⟩ := realization T ht
  exact triple_partners_equal full cov (mem_filter.mp rl).2
    (mem_filter.mp sl).2 (mem_filter.mp tl).2 interS interT

#print axioms physical_admissible
#print axioms availability_prune
#print axioms incompatible_sound
#print axioms tripleIncompatible_sound
#print axioms physical_matching

end CoverForty.SmallCore
