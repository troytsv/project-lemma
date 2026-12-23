module

public import Lemma030.LineCases
public import Lemma030.Expansion

@[expose] public section

/-! The endpoint tests for an extra short edge or an extra long edge.
The only possible contacts with the initial path are at its two ends. -/

namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)} {x y : ZMod p}

def base (p : ℕ) : Finset (ZMod p) := {0,1,3}

lemma base_size (hp : 3 < p) : (base p).card = 3 := by
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using nz (by decide : 0 < 3) hp
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using nz (p := p) (by decide : 0 < 2) (by omega)
  have h13 : (1 : ZMod p) ≠ 3 := fun he => h2 (by
    rw [show (2 : ZMod p) = 3-1 by ring,← he,sub_self])
  exact card_eq_three.mpr ⟨0,1,3,zero_ne_one,h3.symm,h13,rfl⟩

lemma base_sub (h0 : 0 ∈ B) (h1 : 1 ∈ B) (h3 : 3 ∈ B) : base p ⊆ B := by
  intro x hx
  simp only [base,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;> assumption

lemma unit_ne (a : ZMod p) : a ≠ a+1 := fun he => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using he.symm)

lemma pair_ne (hp : 2 < p) (a : ZMod p) : a ≠ a+2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using nz (by decide : 0 < 2) hp
  exact fun he => h2 (by simpa using he.symm)

lemma not_two (h : Free B) (h0 : 0 ∈ B) (h1 : 1 ∈ B) : 2 ∉ B :=
  fun ht => zero_ne_one (h _ h0 _ h1 _ ht (by ring))

lemma short_end (h : Free B) (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    (hx : x ∈ B) (hx' : x+1 ∈ B) (hn : x ≠ 0) :
    x+1 ∉ base p ∧ (x = 3 ∨ x ∉ base p) := by
  have h2 := not_two h h0 h1
  have hu : x ≠ 1 := fun e => h2 (by rw [e, show (1 : ZMod p)+1 = 2 by ring] at hx'; exact hx')
  have hv : x+1 ≠ 0 := fun e => hn (h _ hx _ h0 _ h1 (by rw [e]; simp))
  have hw : x+1 ≠ 1 := fun e => hn (by simpa using e)
  have hz : x+1 ≠ 3 := fun e => h2 (by
    have he : x = 2 := by rw [show x = x+1-1 by ring,e]; ring
    exact he ▸ hx)
  simp only [base,mem_insert,mem_singleton]
  grind

lemma long_end (h : Free B) (h0 : 0 ∈ B) (h1 : 1 ∈ B) (h3 : 3 ∈ B)
    (hy : y ∈ B) (hy' : y+2 ∈ B) (hn : y ≠ 1) :
    y ∉ base p ∧ (y+2 = 0 ∨ y+2 ∉ base p) := by
  have h2 := not_two h h0 h1
  have hu : y ≠ 0 := fun e => h2 (by simpa [e] using hy')
  have hv : y ≠ 3 := by
    intro e
    have := h _ h1 _ h3 _ hy' (by rw [e]; ring)
    exact hn (e.trans this.symm)
  have hw : y+2 ≠ 1 := by
    intro e
    have he : y = -1 := by rw [show y = y+2-2 by ring,e]; ring
    exact hu (h _ hy _ h0 _ h1 (by rw [he]; ring))
  have hz : y+2 ≠ 3 := fun e => hn (by rw [show y = y+2-2 by ring,e]; ring)
  simp only [base,mem_insert,mem_singleton]
  grind

lemma fill_two (hn : B.card = 5) (hs : base p ⊆ B)
    (hx : x ∈ B) (hy : y ∈ B) (hnx : x ∉ base p) (hny : y ∉ base p) (hne : x ≠ y) :
    B = {0,1,3,x,y} := by
  have hp := p_card B
  have hc : (insert x (insert y (base p))).card = 5 := by
    rw [card_insert_of_notMem (by simp [hne,hnx]),card_insert_of_notMem hny,base_size (by omega)]
  have he := eq_of_subset_of_card_le
    (insert_subset hx (insert_subset hy hs)) (hc.symm ▸ hn.le)
  rw [← he]
  ext t
  simp only [base,mem_insert,mem_singleton]
  grind

lemma fill_three {z : ZMod p} (hn : B.card = 6) (hs : base p ⊆ B)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (hnx : x ∉ base p) (hny : y ∉ base p) (hnz : z ∉ base p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : B = {0,1,3,x,y,z} := by
  have hp := p_card B
  have hc : (insert x (insert y (insert z (base p)))).card = 6 := by
    rw [card_insert_of_notMem (by simp [hxy,hxz,hnx]),card_insert_of_notMem (by simp [hyz,hny]),
      card_insert_of_notMem hnz,base_size (by omega)]
  have he := eq_of_subset_of_card_le
    (insert_subset hx (insert_subset hy (insert_subset hz hs))) (hc.symm ▸ hn.le)
  rw [← he]
  ext t
  simp only [base,mem_insert,mem_singleton]
  grind

lemma fill_one (hn : B.card = 5) (hs : base p ⊆ B)
    (hx : x ∈ B) (hnx : x ∉ base p) : ∃ t, B = {0,1,3,x,t} := by
  have hp := p_card B
  obtain ⟨t,ht⟩ := one_more (insert_subset hx hs)
    (by rw [card_insert_of_notMem hnx,base_size (by omega),hn])
  refine ⟨t,?_⟩
  rw [ht]
  ext a
  simp only [base,mem_insert,mem_singleton]
  grind

end Reflection
