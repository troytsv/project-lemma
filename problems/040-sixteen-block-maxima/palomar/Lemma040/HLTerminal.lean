module

public import Lemma040.HLCost
public import Lemma040.HSRows
public import Lemma040.Question

@[expose] public section

namespace HighLiteral16
open Heavy16 Heavy16.Price Finset Prefix16
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {A q : List Nat} {b g : Nat} {e : Equiv.Perm Nat} {F : Family}

/-- All entries of the marked list are paid exactly once, irrespective of row order. -/
theorem payments (row : send e F = fam A) (nd : (A.map cells).Nodup) (q : List Nat) :
    (A.map (Cov.HighSuffix.value q)).sum = ∑ S ∈ F, cost (pull e q) S := by
  rw [← back_set row, List.sum_toFinset _ (back_nodup e nd), List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  change Cov.HighSuffix.value q a = cost (pull e q) (original e a)
  exact (at_mask q (by rw [original, image_image, e.self_comp_symm, image_id])).symm

/-- This also pays unlisted fours, larger masks and masks of zero weight.
    Only the original intersections with F are needed. -/
theorem base_on (fix : fixes e) (row : send e F = fam A)
    (lit : Cov.HighSuffix.Literal A q b g) {S : Mask}
    (small : S ⊆ range 16) (large : 4 ≤ S.card)
    (meets : ∀ T ∈ F, (S ∩ T).Nonempty) :
    b ≤ cost (pull e q) S := by
  have dom : S.image e ⊆ range 16 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact inside fix j (small hj)
  obtain ⟨x,hx,repr⟩ := represent _ dom
  rw [at_mask q repr]
  apply lit.base x hx
  · rwa [count_cells, repr, card_image_of_injective S e.injective]
  · intro a ha
    have mem : cells a ∈ send e F := by rw [row]; exact member.mpr ⟨a,ha,rfl⟩
    obtain ⟨T,hT,eq⟩ := mem_image.mp mem
    obtain ⟨i,hi⟩ := meets T hT
    obtain ⟨hs,ht⟩ := mem_inter.mp hi
    have u : e i ∈ cells x := by rw [repr]; exact mem_image_of_mem e hs
    have v : e i ∈ cells a := by rw [← eq]; exact mem_image_of_mem e ht
    exact ⟨e i, permutes fix (mem_range.mp (small hs)),
      (mem_cells.mp u).2, (mem_cells.mp v).2⟩

/-- Before using any mass estimates, pull the same price back to the given
    family. No positivity, order or tie convention is needed on F. -/
theorem on_original {Ω : Family} {v : Weight}
    (domain : ∀ S ∈ Ω, S ⊆ range 16)
    (large : ∀ S ∈ Ω, 4 ≤ S.card)
    (meets : ∀ S ∈ Ω, ∀ T ∈ F, (S ∩ T).Nonempty)
    (nd : (A.map cells).Nodup) (fix : fixes e)
    (row : send e F = fam A) (lit : Cov.HighSuffix.Literal A q b g) :
    High Ω F v (pull e q) b g := by
  constructor
  · intro S hS
    have h := (mem_filter.mp hS).1
    exact base_on fix row lit (domain S h) (large S h) (meets S h)
  · intro S hS
    have h : S.image e ∈ fam A := row ▸ mem_image_of_mem (fun T : Mask => T.image e) hS
    obtain ⟨a,ha,eq⟩ := member.mp h
    rw [at_mask q eq]
    exact lit.listed a ha
  · rw [← row_length row nd, ← payments row nd]
    exact lit.credit
  · rw [total fix lit.len]
    exact lit.strict

/-- Entry for a legal terminal. The ambient family, its weights, the selected
    members and both integer thresholds are exactly those of the caller. -/
theorem terminal {Ω F : Family} {w v : Weight} {A q : List Nat} {b g : Nat}
    {e : Equiv.Perm Nat} (sc : Scaled Ω w v) (sub : F ⊆ Ω) (ok : Question.legal A)
    (fix : Prefix16.fixes e) (row : Prefix16.send e F = Prefix16.fam A)
    (lit : Cov.HighSuffix.Literal A q b g) :
    ∃ p, Heavy16.Price.High Ω F v p b g :=
  ⟨pull e q, on_original sc.sub (fun _ h => Heavy16.size sc h)
    (fun S hs T ht => sc.meet S hs T (sub ht)) (distinct ok.1) fix row lit⟩

end HighLiteral16
