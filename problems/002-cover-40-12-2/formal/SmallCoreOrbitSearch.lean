import SmallCorePrefix

/-! Exhaustive search for singleton extensions of a small physical prefix. -/
namespace CoverForty.SmallCore
open Finset Incidence

def PrefixGood (P : Prefix) : Prop :=
  (∀ T ∈ P.toFinset, prefixCharge P T ≤ 8) ∧
  (∀ T ∈ P.toFinset, ∀ S ∈ P.toFinset, (T ∩ S).Nonempty) ∧
  tripleMatching P.toFinset ∧ ∀ i, prefixLoad P i ≤ 12

instance (P : Prefix) : Decidable (PrefixGood P) := by
  unfold PrefixGood
  infer_instance

theorem prefixGood_mono {P Q : Prefix} (hq : PrefixGood Q) (sub : P ≤ Q) :
    PrefixGood P := by
  have contents : P.toFinset ⊆ Q.toFinset := fun T ht =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le sub (Multiset.mem_toFinset.mp ht))
  refine ⟨?_,?_,?_,?_⟩
  · intro T ht
    have le : prefixCharge P T ≤ prefixCharge Q T := by
      obtain ⟨rest,rfl⟩ := Multiset.le_iff_exists_add.mp sub
      simp [prefixCharge,Multiset.map_add,Multiset.sum_add]
    exact le.trans (hq.1 T (contents ht))
  · intro T ht S hs
    exact hq.2.1 T (contents ht) S (contents hs)
  · intro R hr S hs T ht
    exact hq.2.2.1 R (contents hr) S (contents hs) T (contents ht)
  · intro i
    exact (Multiset.card_le_card (Multiset.filter_le_filter (fun T => i ∈ T) sub)).trans (hq.2.2.2 i)

theorem physical_prefixGood {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {P : Finset Point} (pLow : P ⊆ low B) :
    PrefixGood (prefixRows B P) := by
  classical
  have cap (i : Block) := (full i).le
  have phys (T : Mask) (h : T ∈ (prefixRows B P).toFinset) : ∃ x ∈ P, row B x = T := by
    simpa only [prefixRows,Multiset.mem_toFinset,Multiset.mem_map,mem_val] using h
  refine ⟨?_,?_,?_,?_⟩
  · intro T ht
    obtain ⟨x,hx,rfl⟩ := phys T ht
    have rank4 := (mem_filter.mp (pLow hx)).2
    have budget := row_budget cap cov x
    have self : excess B x x = 3 := by
      change (row B x).card = 4 at rank4
      simp [excess,hits,rank4]
    have total := sum_erase_add (s := (univ : Finset Point)) (f := excess B x) (mem_univ x)
    rw [self] at total
    have subset := sum_le_sum_of_subset (f := excess B x) (subset_univ P)
    have eq : prefixCharge (prefixRows B P) (row B x) = ∑ y ∈ P, excess B x y := by
      rw [prefixCharge,prefixRows,Multiset.map_map]
      rfl
    omega
  · intro T ht S hs
    obtain ⟨x,_,rfl⟩ := phys T ht
    obtain ⟨y,_,rfl⟩ := phys S hs
    exact card_pos.mp (positive_hits cov x y)
  · simpa using physical_matching full cov pLow (K := ∅) (empty_subset _)
  · intro i
    have eq : prefixLoad (prefixRows B P) i = (P.filter fun z => i ∈ row B z).card := by
      rw [prefixLoad,prefixRows,Multiset.filter_map,Multiset.card_map]
      rfl
    rw [eq]
    apply (card_le_card ?_).trans (cap i)
    intro z hz
    simpa [row] using (mem_filter.mp hz).2

private def AppendGood (P : Prefix) (x : Mask) : Prop :=
  prefixCharge P x + rowExcess x x ≤ 8 ∧
  (∀ R ∈ P.toFinset, (R ∩ x).Nonempty ∧ prefixCharge P R + rowExcess R x ≤ 8) ∧
  (∀ R ∈ P.toFinset, (R ∩ x).card = 3 → ∀ S ∈ P.toFinset,
    ((R ∩ S).card = 3 → S = x) ∧ ((x ∩ S).card = 3 → S = R)) ∧
  ∀ i ∈ x, prefixLoad P i + 1 ≤ 12

private instance (P : Prefix) (x : Mask) : Decidable (AppendGood P x) := by
  unfold AppendGood
  infer_instance

private theorem append_good_of_prefixGood {P : Prefix} {x : Mask}
    (h : PrefixGood (x ::ₘ P)) : AppendGood P x := by
  have here : x ∈ (x ::ₘ P).toFinset := by simp
  have old {R : Mask} (hr : R ∈ P.toFinset) : R ∈ (x ::ₘ P).toFinset := by
    simp only [Multiset.toFinset_cons,mem_insert]
    exact Or.inr hr
  have budget (R : Mask) (hr : R ∈ (x ::ₘ P).toFinset) :
      prefixCharge P R + rowExcess R x ≤ 8 := by
    simpa [prefixCharge,add_comm] using h.1 R hr
  refine ⟨budget x here,fun R hr => ⟨h.2.1 R (old hr) x here,budget R (old hr)⟩,?_,?_⟩
  · intro R hr hit S hs
    exact ⟨fun rs => h.2.2.1 R (old hr) S (old hs) x here rs hit,
      fun xs => h.2.2.1 x here S (old hs) R (old hr) xs (by simpa [inter_comm] using hit)⟩
  · intro i hi
    have le := h.2.2.2 i
    simpa [prefixLoad,hi,add_comm] using le

private def searchFuel : ℕ → Prefix → ℕ → List Mask → Bool
  | _, _, 0, _ => true
  | 0, _, _+1, _ => false
  | _+1, _, _+1, [] => false
  | fuel+1, P, n+1, x::rest =>
    if rest.length < n then false else
      (decide (AppendGood P x) &&
        searchFuel fuel (x ::ₘ P) n (rest.filter fun y => decide ((x ∩ y).Nonempty))) ||
        searchFuel fuel P (n+1) rest

/-- A failed search excludes any continuation lying in the supplied pool. -/
def search (P : Prefix) (n : ℕ) (pool : List Mask) : Bool :=
  searchFuel pool.length P n pool

set_option maxHeartbeats 50000 in
private theorem searchFuel_complete (fuel : ℕ) (P : Prefix) (pool : List Mask)
    (enough : pool.length ≤ fuel) {F : Finset Mask}
    (sub : F ⊆ pool.toFinset) (good : PrefixGood (P + F.val)) :
    searchFuel fuel P F.card pool = true := by
  have len : F.card ≤ pool.length := (card_le_card sub).trans (List.toFinset_card_le _)
  induction fuel generalizing P pool F with
  | zero =>
    have size : F.card = 0 := by omega
    simp [size,searchFuel]
  | succ fuel ih =>
    by_cases empty : F.card = 0
    · simp [searchFuel,empty]
    obtain ⟨n,field⟩ := Nat.exists_eq_succ_of_ne_zero empty
    cases pool with
    | nil => simp [field] at len
    | cons x rest =>
      have restLen : n ≤ rest.length := by simp [field] at len; omega
      have leftFuel : rest.length ≤ fuel := by simpa using enough
      rw [field,searchFuel,ite_eq_right (by omega)]
      by_cases hx : x ∈ F
      · have one := Multiset.cons_erase (show x ∈ F.val from hx)
        have eq : (x ::ₘ P) + (F.erase x).val = P + F.val := by
          rw [Multiset.cons_add,erase_val,add_comm P (F.val.erase x),← Multiset.cons_add,one,add_comm]
        have psub : x ::ₘ P ≤ P + F.val := by
          rw [← eq]
          exact Multiset.le_iff_exists_add.mpr ⟨_,rfl⟩
        have now := append_good_of_prefixGood (prefixGood_mono good psub)
        have child : F.erase x ⊆ (rest.filter fun y => decide ((x ∩ y).Nonempty)).toFinset := by
          intro y hy
          obtain ⟨ne,yf⟩ := mem_erase.mp hy
          have ym : y ∈ x :: rest := List.mem_toFinset.mp (sub yf)
          have inRest : y ∈ rest := (List.mem_cons.mp ym).resolve_left ne
          have meet := good.2.1 x (by simp [hx]) y (by simp [yf])
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨inRest,decide_eq_true meet⟩)
        have childBound : (F.erase x).card ≤ (rest.filter fun y => decide ((x ∩ y).Nonempty)).length :=
          (card_le_card child).trans (List.toFinset_card_le _)
        have dec := ih (x ::ₘ P) _ ((List.length_filter_le _ _).trans leftFuel)
          child (eq.symm ▸ good) childBound
        rw [card_erase_of_mem hx,show F.card - 1 = n by omega] at dec
        simp only [decide_eq_true now,dec,Bool.true_and,Bool.true_or]
      · have tail : F ⊆ rest.toFinset := by
          intro y hy
          have inPool := List.mem_cons.mp (List.mem_toFinset.mp (sub hy))
          exact List.mem_toFinset.mpr (inPool.resolve_left (fun eq => hx (eq ▸ hy)))
        have restBound : F.card ≤ rest.length := (card_le_card tail).trans (List.toFinset_card_le _)
        have later := ih P rest leftFuel tail good restBound
        rw [field] at later
        simp only [later,Bool.or_true]

theorem search_complete (P : Prefix) (pool : List Mask) {F : Finset Mask}
    (sub : F ⊆ pool.toFinset) (good : PrefixGood (P + F.val)) :
    search P F.card pool = true :=
  searchFuel_complete pool.length P pool le_rfl sub good

#print axioms search_complete
#print axioms physical_prefixGood

end CoverForty.SmallCore
