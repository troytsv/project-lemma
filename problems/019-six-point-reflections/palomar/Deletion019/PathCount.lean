module

public import Deletion019.PathTypes
public import Mathlib.Data.Finset.Powerset

@[expose] public section

open Finset Modular019

namespace Score27Path

variable {K : Type*} [CommRing K] [DecidableEq K]

private theorem match_of_double {A : Finset K} {r : K}
    (hcard : (Score27.fiber A r).card = 2)
    (hdisj : ∀ q ∈ Score27.fiber A r, ∀ s ∈ Score27.fiber A r, q ≠ s →
      Disjoint ({q.1, q.2} : Finset K) {s.1, s.2}) :
    ∃ a b c d : K, Match A true r a b c d := by
  obtain ⟨q, s, hne, hfiber⟩ := card_eq_two.mp hcard
  have hq : q ∈ Score27.fiber A r := by rw [hfiber]; simp
  have hs : s ∈ Score27.fiber A r := by rw [hfiber]; simp
  obtain ⟨hqOff, hqR⟩ := mem_filter.mp hq
  obtain ⟨hsOff, hsR⟩ := mem_filter.mp hs
  obtain ⟨hq₁, hq₂, hqne⟩ := mem_offDiag.mp hqOff
  obtain ⟨hs₁, hs₂, hsne⟩ := mem_offDiag.mp hsOff
  have sep {a b : K} (ha : a ∈ ({q.1, q.2} : Finset K)) (hb : b ∈ ({s.1, s.2} : Finset K)) :
      a ≠ b := by
    rintro rfl
    exact disjoint_left.mp (hdisj q hq s hs hne) ha hb
  exact ⟨q.1, s.1, q.2, s.2, hq₁, hs₁, hq₂, hs₂,
    sep (by simp) (by simp), hqne, sep (by simp) (by simp),
    (sep (by simp : q.2 ∈ ({q.1, q.2} : Finset K))
      (by simp : s.1 ∈ ({s.1, s.2} : Finset K))).symm,
    hsne, sep (by simp) (by simp), ⟨hqR, hsR⟩⟩

omit [DecidableEq K] in
private theorem other_side {A : Finset K} {r a b c d : K} (m : Match A true r a b c d) :
    Match A false r c d a b :=
  ⟨m.hc, m.hd, m.ha, m.hb, m.cd, m.ac.symm, m.bc.symm, m.ad.symm, m.bd.symm, m.ab, m.eqs⟩

omit [DecidableEq K] in
private theorem swap_pairs {A : Finset K} {i : Bool} {r a b c d : K} (m : Match A i r a b c d) :
    Match A i r b a d c := by
  refine ⟨m.hb, m.ha, m.hd, m.hc, m.ab.symm, m.bd, m.bc, m.ad, m.ac, m.cd.symm, ?_⟩
  cases i <;> exact ⟨m.eqs.2, m.eqs.1⟩

omit [CommRing K] in
private theorem align_pair {a b c d : K} (hne : c ≠ d) (h : ({a, b} : Finset K) = {c, d}) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hc : c ∈ ({c, d} : Finset K) := by simp
  have hd : d ∈ ({c, d} : Finset K) := by simp
  rw [← h, mem_insert, mem_singleton] at hc hd
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact (hne (hc.trans hd.symm)).elim
  · exact Or.inl ⟨hc, hd⟩
  · exact Or.inr ⟨hc, hd⟩
  · exact (hne (hc.trans hd.symm)).elim

/-- The 18 tagged sides of the doubled values meet in one of the 15 unordered point pairs. -/
theorem path_count {A : Finset K} (hc : A.card = 6) (hf : ProgressionFree A)
    (h : (reflections A).card ≤ 27) (hdel : ∀ z ∈ A, 22 ≤ (reflections (A.erase z)).card) :
    ∃ r s : K, r ≠ s ∧ ∃ i j : Bool, ∃ a b c d u v : K,
      Match A i r a b c d ∧ Match A j s a b u v := by
  classical
  let doubles := (offReflections A).filter (fun r => (Score27.fiber A r).card = 2)
  have hdoubles : doubles.card = 9 := (Score27.fiber_counts hc hf h hdel).2
  have choose_match (r : {r : K // r ∈ doubles}) :
      ∃ a b c d : K, Match A true r.val a b c d := by
    obtain ⟨hr, hcard⟩ := mem_filter.mp r.property
    rcases Score27.fiber_structure hc hf h hdel hr with h₁ | ⟨_, hdisj⟩
    · omega
    · exact match_of_double hcard hdisj
  choose a b c d hm using choose_match
  let ports (w : {r : K // r ∈ doubles} × Bool) : (K × K) × (K × K) :=
    if w.2 then ((a w.1, b w.1), (c w.1, d w.1)) else ((c w.1, d w.1), (a w.1, b w.1))
  let central (w : {r : K // r ∈ doubles} × Bool) : Finset K := {(ports w).1.1, (ports w).1.2}
  let tagged : Finset ({r : K // r ∈ doubles} × Bool) := doubles.attach ×ˢ univ
  have match_ports (w : {r : K // r ∈ doubles} × Bool) :
      Match A w.2 w.1.val (ports w).1.1 (ports w).1.2 (ports w).2.1 (ports w).2.2 := by
    obtain ⟨r, i⟩ := w
    cases i
    · exact other_side (hm r)
    · exact hm r
  have hmaps : Set.MapsTo central tagged (A.powersetCard 2) := by
    intro w _
    have mw := match_ports w
    refine mem_powersetCard.mpr ⟨?_, card_pair mw.ab⟩
    intro k hk
    simp only [central, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact mw.ha
    · exact mw.hb
  have htagged : tagged.card = 18 := by simp [tagged, card_product, hdoubles]
  have hlt : (A.powersetCard 2).card < tagged.card := by
    rw [card_powersetCard, hc, htagged]
    decide
  obtain ⟨x, _, y, _, hxy, hkey⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hdiff : x.1.val ≠ y.1.val := by
    intro heq
    obtain ⟨x, i⟩ := x
    obtain ⟨y, j⟩ := y
    have hsame : x = y := Subtype.ext heq
    subst y
    have hsep : ({a x, b x} : Finset K) ≠ {c x, d x} := by
      intro hpair
      have hmem : a x ∈ ({c x, d x} : Finset K) := hpair ▸ (mem_insert_self _ _)
      simp [(hm x).ac, (hm x).ad] at hmem
    cases i <;> cases j
    · exact hxy rfl
    · exact hsep hkey.symm
    · exact hsep hkey
    · exact hxy rfl
  refine ⟨x.1.val, y.1.val, hdiff, x.2, y.2, (ports x).1.1, (ports x).1.2,
    (ports x).2.1, (ports x).2.2, ?_⟩
  rcases align_pair (match_ports y).ab hkey with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨(ports y).2.1, (ports y).2.2, match_ports x, ?_⟩
    simpa only [h₁, h₂] using match_ports y
  · refine ⟨(ports y).2.2, (ports y).2.1, match_ports x, ?_⟩
    simpa only [h₁, h₂] using swap_pairs (match_ports y)

#print axioms path_count

end Score27Path
