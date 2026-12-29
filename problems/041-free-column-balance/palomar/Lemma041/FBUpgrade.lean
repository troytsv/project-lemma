module

public import Lemma041.FBParts

@[expose] public section

namespace FreeBalance
open Finset

private theorem repeat_cross {α ι γ : Type*} [DecidableEq α]
    {s d : Finset α} {p : α} {q t : ℕ}
    {A X L R : ι → Finset α} {C : γ → Finset α}
    (hp : p ∈ d) (f : Parts s d p q t X L R)
    (h : Covered s A C) (side : ∀ i, Side s (A i) (X i))
    (saved : ∀ i Y, Side s (A i) Y → Y.card ≤ t → ∀ j, Meet d (C j))
    (i : ι) (j : γ) : ∀ U, Side (s.disjSum d) ((L i).disjSum (R i)) U →
      Meet U (repeatRows d C j) := by
  rintro _ (rfl|rfl)
  · obtain ⟨a,ha,hc⟩ := h.cross i j _ (side i)
    exact ⟨.inl a,inl_mem_disjSum.mpr (f.keep i ha),inl_mem_disjSum.mpr hc⟩
  · by_cases a : (X i).card ≤ t
    · obtain ⟨x,hx,hc⟩ := saved i _ (side i) a j
      refine ⟨.inr x,mem_sdiff.mpr ⟨inr_mem_disjSum.mpr hx,?_⟩,
        inr_mem_disjSum.mpr (mem_inter.mpr ⟨hc,hx⟩)⟩
      rw [inr_mem_disjSum, f.low i a]
      exact notMem_empty _
    obtain ⟨hl,hr⟩ := f.high i (by omega)
    obtain ⟨x,hx,hc⟩ := h.cross i j _ ((side i).other (h.inside i))
    obtain ⟨xs,miss⟩ := mem_sdiff.mp hx
    by_cases eq : x = p
    · subst x
      exact ⟨.inr p,mem_sdiff.mpr ⟨inr_mem_disjSum.mpr hp,
        fun h' => hr miss (inr_mem_disjSum.mp h')⟩,
        inr_mem_disjSum.mpr (mem_inter.mpr ⟨hc,hp⟩)⟩
    · refine ⟨.inl x,mem_sdiff.mpr ⟨inl_mem_disjSum.mpr xs,?_⟩,inl_mem_disjSum.mpr hc⟩
      rw [inl_mem_disjSum,hl,mem_insert]
      exact fun e => e.elim eq miss

/-- Enforce exact minority columns and a common one, retaining every
original constrained projection. The number of new rows is sharp. -/
theorem upgrade {α ι γ : Type*} [DecidableEq α] [Finite ι]
    {s : Finset α} {A : ι → Finset α} {C : γ → Finset α}
    (large : 6 ≤ s.card) (h : Covered s A C) :
    ∃ d ⊆ s, d.card = (s.card - 1) / 3 ∧
      ∃ B : ι → Finset (α ⊕ α),
        Covered (s.disjSum d) B (repeatRows d C) ∧ Canonical (s.disjSum d) B := by
  let r := (s.card - 1) / 3
  let q := (s.card + r) / 2
  let t := q - r - 1
  have ar : 0 < r ∧ r ≤ s.card ∧ t ≤ r ∧ s.card ≤ 2 * q ∧ t + 2 ≤ q ∧
      3 * t + 2 ≤ s.card ∧ 0 < t ∧ t + q < s.card ∧ q ≤ t+1+r ∧
      (2 ≤ t → s.card < 2 * q) := by
    dsimp [t,q,r]
    omega
  obtain ⟨hr,smallR,tr,mid,gap,room,ht,sum,fit,strict⟩ := ar
  obtain ⟨d,ds,dc,save⟩ := reserve h r t smallR tr
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < d.card by omega)
  choose X side le miss using fun i => orient (h.inside i) (ds hp) mid
  obtain ⟨L,R,f⟩ := assemble ds hp mid gap room ht sum (by omega)
    X (fun i => (side i).inside (h.inside i)) (h.anti side) le miss
  let B (i : ι) := (L i).disjSum (R i)
  have ok (i : ι) : B i ⊆ s.disjSum d := disjSum_mono (f.old i) (f.fresh i)
  have size (i : ι) : (B i).card = q := (card_disjSum _ _).trans (f.size i)
  have pin (i : ι) : Sum.inl p ∈ B i := inl_mem_disjSum.mpr (f.pin i)
  have eq : (s.disjSum d).card / 2 = q := by rw [card_disjSum,dc]
  refine ⟨d,ds,dc,B,⟨ok,fun j => disjSum_mono (h.rows j) inter_subset_right,
    ?_,repeat_cross hp f h side save⟩,.inl p,inl_mem_disjSum.mpr (ds hp),
    fun i => ⟨pin i,(size i).trans eq.symm⟩⟩
  intro i j ne
  exact four (ok i) (ok j) (pin i) (pin j) ((size i).trans (size j).symm)
    (by rw [size,size]; omega) (fun e => ne (f.distinct h side miss strict e))

end FreeBalance
