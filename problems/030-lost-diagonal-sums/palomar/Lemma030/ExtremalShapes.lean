module

public import Lemma030.Geometry
public import Lemma030.Strict

@[expose] public section

/-! From a physical set giving a small image to the short-interval
tests. No assumption on the position or ordering of its elements
enters the classification. -/

namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}

theorem strict_five (h : Free B) (hn : B.card = 5) : 16 ≤ (values B).card := by
  have hmin := (all_primes h (by omega)).trans (p_card _)
  have hp : 15 ≤ p := by omega
  by_contra! hc
  have hb : bad 5 16 B := ⟨hn,h,hc⟩
  obtain ⟨C,hs,h0,h1,h3,he⟩ := force_five hb
  have hh := hs.small hb
  have hsub := base_sub h0 h1 h3
  rcases he with he|he
  · obtain ⟨x,hx,hx',hu⟩ := another (a := 0) he
    obtain ⟨ht,hu'⟩ := short_end hh.2.1 h0 h1 hx hx' hu
    rcases hu' with hh'|hh'
    · subst x
      rw [show (3 : ZMod p)+1 = 4 by ring] at hx' ht
      obtain ⟨t,ht⟩ := fill_one hh.1 hsub hx' ht
      apply five_lines (L := a5) (t := t) hp (by simp [fiveList])
      rwa [a5_set, ← ht]
    · apply five_lines (L := c5) (t := x) hp (by simp [fiveList])
      rwa [c5_set, ← fill_two hh.1 hsub hx hx' hh' ht (unit_ne _)]
  · obtain ⟨y,hy,hy',hu⟩ := another (a := 1) he
    obtain ⟨ht,hu'⟩ := long_end hh.2.1 h0 h1 h3 hy hy' hu
    rcases hu' with hh'|hh'
    · have he' := eq_neg_of_add_eq_zero_left hh'
      subst y
      obtain ⟨t,ht⟩ := fill_one hh.1 hsub hy ht
      apply five_lines (L := b5) (t := t) hp (by simp [fiveList])
      rwa [b5_set, ← ht]
    · apply five_lines (L := d5) (t := y) hp (by simp [fiveList])
      rwa [d5_set, ← fill_two hh.1 hsub hy hy' ht hh' (pair_ne (by omega) _)]

private lemma shape_six (h : bad 6 19 B) (h0 : 0 ∈ B) (h1 : 1 ∈ B) (h3 : 3 ∈ B)
    (hu : 2 ≤ r B 1) (hv : 2 ≤ r B 2) :
    ∃ L ∈ sixList, ∃ t, B = points L t := by
  have hn := h.1
  have hf := h.2.1
  have hp := p_card B
  have h03 : (0 : ZMod p) ≠ 3 := by
    have hn := nz (p := p) (by decide : 0 < 3) (by omega)
    simpa using hn.symm
  have hs := base_sub h0 h1 h3
  obtain ⟨x,hx,hx',hu⟩ := another (a := 0) hu
  obtain ⟨y,hy,hy',hv⟩ := another (a := 1) hv
  obtain ⟨ha,ha'⟩ := short_end hf h0 h1 hx hx' hu
  obtain ⟨hb,hb'⟩ := long_end hf h0 h1 h3 hy hy' hv
  have hs' := unit_ne x
  have hl := pair_ne (by omega : 2 < p) y
  have hxy : x ≠ y := by
    intro he
    subst y
    exact hs' (hf _ hx _ hx' _ hy' (by ring))
  have he : x+1 ≠ y+2 := by
    intro e
    apply hxy
    exact (hf _ hy _ hx _ hx' (by
      have : y = x-1 := by rw [show y = y+2-2 by ring,← e]; ring
      rw [this]; ring)).symm
  rcases ha' with hxx|hxx
  · subst x
    have hv' : y+2 ≠ 0 := by
      intro e
      exact hv (hf _ hy _ h1 _ hx' (by rw [eq_neg_of_add_eq_zero_left e]; ring))
    have h4 : 3+1 ≠ y := by
      intro e
      exact h03 (hf _ h0 _ h3 _ hy' (by rw [← e]; ring))
    refine ⟨a6,by simp [sixList],y,?_⟩
    rw [a6_set, ← show (3 : ZMod p)+1 = 4 by ring]
    exact fill_three hn hs hx' hy hy' ha hb (hb'.resolve_left hv') h4 he hl
  rcases hb' with hyy|hyy
  · have ht : y ≠ x+1 := by
      intro e
      rw [e] at hyy
      exact hu (hf _ hx _ h0 _ h3 (by rw [show x+3 = x+1+2 by ring,hyy,zero_add]))
    refine ⟨b6,by simp [sixList],x,?_⟩
    rw [b6_set, ← eq_neg_of_add_eq_zero_left hyy]
    exact fill_three hn hs hy hx hx' hb hxx ha hxy.symm ht hs'
  by_cases htouch : x+1 = y
  · subst y
    refine ⟨c6,by simp [sixList],x,?_⟩
    rw [c6_set, ← show x+1+2 = x+3 by ring]
    have ht : x ≠ x+1+2 := by
      intro e
      exact h03 (add_left_cancel (show x+0 = x+3 by rw [add_zero,← show x+1+2 = x+3 by ring]; exact e))
    exact fill_three hn hs hx hx' hy' hxx ha hyy hs' ht hl
  · have hfull := fill_three hn hs hx hx' hy hxx ha hb hs' hxy htouch
    have he' : y+2 = x := by
      rw [hfull] at hy'
      simp only [base,mem_insert,mem_singleton] at hy' hyy
      grind
    refine ⟨d6,by simp [sixList],y,?_⟩
    rw [d6_set, ← show y+2+1 = y+3 by ring,he']
    exact fill_three hn hs hy hx hx' hb hxx ha hxy.symm (Ne.symm htouch) hs'

theorem class_six (h : Free B) (hn : B.card = 6) (he : (values B).card ≤ 18) :
    p = 19 ∧ Similar B (seed p) := by
  have hp := (all_primes h (by omega)).trans (p_card _)
  have hb : bad 6 19 B := ⟨hn,h,by omega⟩
  obtain ⟨C,hs,h0,h1,h3,hu,hv⟩ := force_six hb
  obtain ⟨L,hl,t,rfl⟩ := shape_six (hs.small hb) h0 h1 h3 hu hv
  obtain ⟨h19,heq⟩ := six_lines (by omega) hl (hs.small hb)
  exact ⟨h19,heq ▸ hs⟩

end Reflection
