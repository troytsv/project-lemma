import TwentySamplePool

namespace CoverForty.TwentySample
open Finset Incidence SmallCore BranchPrice

private theorem preimage_row (e : Equiv.Perm Block) {M : Prefix} {Y : Mask}
    (hy : Y ∈ (M.map (move e)).toFinset) : ∃ X ∈ M.toFinset, move e X = Y := by
  simpa using hy

theorem good_move (e : Equiv.Perm Block) {M : Prefix} (h : PrefixGood M) :
    PrefixGood (M.map (move e)) := by
  have fit := resourceFit_move e (resourceFit_of_good h)
  refine ⟨fit.1,fit.2.1,?_,fit.2.2⟩
  intro R hr S hs T ht rs rt
  obtain ⟨r,ar,rfl⟩ := preimage_row e hr
  obtain ⟨s,as',rfl⟩ := preimage_row e hs
  obtain ⟨t,at',rfl⟩ := preimage_row e ht
  simp only [move,← map_inter,card_map] at rs rt
  exact congrArg (move e) (h.2.2.1 r ar s as' t at' rs rt)

theorem light_move (e : Equiv.Perm Block) {M : Prefix} (h : TripleFit M) :
    TripleFit (M.map (move e)) := by
  intro X hx Y hy a ha b hb ne eq three
  obtain ⟨x,rx,rfl⟩ := preimage_row e hx
  obtain ⟨y,ry,rfl⟩ := preimage_row e hy
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
  simp only [move,← map_erase,card_map,Finset.map_inj] at eq three
  obtain ⟨off,lc,rc⟩ := h x rx y ry i hi j hj (fun same => ne (congrArg e same)) eq three
  have load (k : Block) : prefixLoad (M.map (move e)) (e.toEmbedding k) = prefixLoad M k := by
    simp [prefixLoad,Multiset.filter_map,move,Function.comp_def]
  have common : commonLoad (M.map (move e)) ((move e x).erase (e.toEmbedding i)) = commonLoad M (x.erase i) := by
    rw [show (move e x).erase (e.toEmbedding i) = move e (x.erase i) from (map_erase ..).symm]
    unfold commonLoad
    rw [Multiset.filter_map,Multiset.card_map]
    simp only [Function.comp_def,move,map_subset_map]
  refine ⟨?_,?_,?_⟩
  rotate_left
  · rw [common,load i]; exact lc
  · rw [common,load j]; exact rc
  intro U hu ai bj
  obtain ⟨u,ru,rfl⟩ := preimage_row e hu
  exact off u ru (by simpa [move] using ai) (by simpa [move] using bj)

theorem model_move {d : ℕ} {R : Fin 5 → ℕ} {M : Prefix} (model : SampleModel d R M)
    (e : Equiv.Perm Block) (σ : Equiv.Perm (Fin 5))
    (fix : ∀ j, move e (maskRow (R j)) = maskRow (R (σ j)))
    (color : ∀ j, marked d (σ j) ↔ marked d j) : SampleModel d R (M.map (move e)) := by
  obtain ⟨size,good,light,four,counts,out⟩ := model
  have inj : Function.Injective (move e) := Finset.map_injective e.toEmbedding
  have count (T : Mask) : (M.map (move e)).count (move e T) = M.count T :=
    Multiset.count_map_eq_count' _ _ inj _
  refine ⟨by simpa using size,good_move e good,light_move e light,?_,?_,?_⟩
  · intro T ht
    obtain ⟨U,hu,rfl⟩ := preimage_row e ht
    simpa [move] using four U hu
  · intro j
    obtain ⟨k,rfl⟩ := σ.surjective j
    rw [← fix,count,counts]
    simp only [color]
  · intro T ht outside
    obtain ⟨U,hu,rfl⟩ := preimage_row e ht
    rw [count]
    exact out U hu (fun j eq => outside (σ j) (eq ▸ fix j))

#print axioms model_move
end CoverForty.TwentySample
