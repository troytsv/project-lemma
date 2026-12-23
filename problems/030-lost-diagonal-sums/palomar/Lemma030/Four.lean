module

public import Lemma030.Three

@[expose] public section

/-! Four centres. Overlapping edges give a translate of {0,1,3},
and disjoint edges already specify the second four-point form. -/

namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}

lemma fill_four (h : Similar B C) (hp : 11 ≤ p) (hc : C.card = 4)
    (h0 : 0 ∈ C) (h1 : 1 ∈ C) (h3 : 3 ∈ C) :
    ∃ L t, (L = a4 ∨ L = b4) ∧ Similar B (points L t) := by
  obtain ⟨t,ht⟩ := one_more (base_sub h0 h1 h3) (by rw [hc,base_size (by omega)])
  have he : C = points a4 t := by
    rw [ht,a4_set]
    ext
    simp only [base,mem_insert,mem_singleton]
    tauto
  exact ⟨_,_,Or.inl rfl,he ▸ h⟩

lemma four_forms (h : Free B) (hp : 11 ≤ p) (hn : B.card = 4)
    (hl : (off B).card < 2*B.card) :
    ∃ L t, (L = a4 ∨ L = b4) ∧ Similar B (points L t) := by
  obtain ⟨d,hd,hr,hr'⟩ := low_edge h (by omega) hl
  obtain ⟨x,hx,hx'⟩ := has_edge hr
  obtain ⟨C,hs,h0,h1,_,he⟩ := normalize hd hx hx'
  have hc : Free C := by
    obtain ⟨a,u,hu,rfl⟩ := hs
    exact copy_free h _ hu
  have hn' : C.card = 4 := by
    obtain ⟨a,u,hu,rfl⟩ := hs
    rw [copy_card _ _ hu,hn]
  have hr2 : 0 < r C 2 := by rw [he,two_mul]; exact hr'
  obtain ⟨y,hy,hy'⟩ := has_edge hr2
  by_cases ha : y = 1
  · rw [ha,show (1 : ZMod p)+2 = 3 by ring] at hy'
    exact fill_four hs hp hn' h0 h1 hy'
  by_cases hb : y+2 = 0
  · have hs' := hs.trans (rotate (a := 1))
    refine fill_four hs' hp ?_ ?_ ?_ ?_
    · obtain ⟨a,u,hu,hx''⟩ := hs'
      rw [← hx'',copy_card _ _ hu,hn]
    · exact mem_image.mpr ⟨1,h1,sub_self _⟩
    · exact mem_image.mpr ⟨0,h0,sub_zero _⟩
    · exact mem_image.mpr ⟨y,hy,by rw [show 1-y = 3-(y+2) by ring,hb,sub_zero]⟩
  have hy0 : y ≠ 0 := fun he' => not_two hc h0 h1 (by simpa [he'] using hy')
  have hy1 : y+2 ≠ 1 := by
    intro he'
    exact hy0 (hc _ hy _ h0 _ h1 (by rw [show y+1 = (y+2)-1 by ring,he',sub_self,zero_add]))
  have ht : points b4 y = C := by
    rw [b4_set]
    refine eq_of_subset_of_card_le (insert_subset h0 (insert_subset h1
      (insert_subset hy (singleton_subset_iff.mpr hy')))) ?_
    rw [hn', card_eq_four.mpr ⟨0,1,y,y+2,zero_ne_one,hy0.symm,Ne.symm hb,Ne.symm ha,
      hy1.symm,pair_ne (by omega) y,rfl⟩]
  exact ⟨_,_,Or.inr rfl,ht.symm ▸ hs⟩

local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

def quad (p : ℕ) (i : ZMod p) : Finset (ZMod p) := {0,1,3,i}

private lemma orbits11 :
    Similar (points a4 9) (quad 11 4) ∧ Similar (points b4 5) (quad 11 4) :=
  ⟨⟨0,4,by decide,by decide +kernel⟩,⟨1,2,by decide,by decide +kernel⟩⟩

private lemma orbits13 :
    Similar (points b4 4) (quad 13 9) ∧ Similar (points b4 8) (quad 13 9) :=
  ⟨⟨1,2,by decide,by decide +kernel⟩,⟨1,8,by decide,by decide +kernel⟩⟩

lemma low_four (hf : Free B) (hn : B.card = 4) (ho : (off B).card < 2*B.card) :
    (p = 11 ∧ Similar B (quad p 4)) ∨ (p = 13 ∧ Similar B (quad p 9)) := by
  have hp : 11 ≤ p := by
    have := prime_quantitative hf (by omega)
    rw [hn] at this
    have := p_card (values B)
    have := split_card B
    have he : p ≠ 10 := by
      rintro rfl
      exact absurd (Fact.out (p := Nat.Prime 10)) (by decide)
    omega
  obtain ⟨L,t,hl,hs⟩ := four_forms hf hp hn ho
  have hb : bad 4 12 (points L t) := hs.small ⟨hn,hf,by have := split_card B; omega⟩
  by_cases hw : 23 ≤ p
  · exfalso
    apply not_le.mpr hb.2.2
    rcases hl with rfl|rfl
    · exact lines_sound check_a4 hw hb.1 hb.2.1
    · exact lines_sound check_b4 hw hb.1 hb.2.1
  have hpo : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
    have := Fact.out (p := p.Prime)
    interval_cases p <;> first | omega | exact absurd this (by decide)
  rcases hpo with rfl|rfl|rfl|rfl
  · refine Or.inl ⟨rfl,?_⟩
    rcases hl with rfl|rfl
    · rcases a4_11 t hb with rfl|rfl
      · rw [a4_set] at hs
        exact hs
      · exact hs.trans orbits11.1
    · rw [b4_11 t hb] at hs
      exact hs.trans orbits11.2
  · refine Or.inr ⟨rfl,?_⟩
    rcases hl with rfl|rfl
    · rw [a4_13 t hb,a4_set] at hs
      exact hs
    · rcases b4_13 t hb with rfl|rfl
      · exact hs.trans orbits13.1
      · exact hs.trans orbits13.2
  · exfalso
    rcases hl with rfl|rfl
    · exact a4_17 t hb
    · exact b4_17 t hb
  · exfalso
    rcases hl with rfl|rfl
    · exact a4_19 t hb
    · exact b4_19 t hb

lemma small_facts :
    (quad 11 4).card = 4 ∧ (quad 13 9).card = 4 ∧
    Free (quad 11 4) ∧ Free (quad 13 9) ∧
    (off (quad 11 4)).card = 7 ∧ (off (quad 13 9)).card = 6 ∧
    (sums (quad 11 4) (quad 11 4)).card = 9 ∧
    (∀ m, m ∈ sums (quad 13 9) (quad 13 9) ∨ 8 ≤ (wall (quad 13 9) m).card) := by
  decide +kernel

lemma narrow_four (h : Narrow A B) (hn : B.card = 4) : False := by
  obtain ⟨h4,h4',_,_,_,_,h9,hw⟩ := small_facts
  rcases low_four h.free hn h.cut with ⟨rfl,hs⟩|⟨rfl,hs⟩
  · obtain ⟨X,hx⟩ := h.transfer hs
    have he : quad 11 4 = X := eq_of_subset_of_card_le hx.sub (by have := hx.size; omega)
    have := hx.near
    rw [← he,h9] at this
    omega
  · obtain ⟨X,hx⟩ := h.transfer hs
    obtain ⟨m,hn',hm⟩ := hx.missing
    have := (hw m).resolve_left hn'
    omega

end Reflection
