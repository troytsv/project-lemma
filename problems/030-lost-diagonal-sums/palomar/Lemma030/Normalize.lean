module

public import Lemma030.SmallPrimes
public import Lemma030.Rigidity

@[expose] public section

/-! Normalize one edge, or an adjacent short and long edge, by a single
affine map of the whole set. -/
namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {B C : Finset (ZMod p)}

def Similar (B C : Finset (ZMod p)) := ∃ a u, u ≠ 0 ∧ copy B a u = C

lemma Similar.trans {W : Finset (ZMod p)} (h : Similar B C) (g : Similar C W) :
    Similar B W := by
  obtain ⟨a,u,hu,rfl⟩ := h
  obtain ⟨b,v,hv,rfl⟩ := g
  exact ⟨b+v*a,v*u,mul_ne_zero hv hu,(copy_copy _ _ _ _ _).symm⟩

lemma Similar.small {n k : ℕ} (h : Similar B C) (hb : bad n k B) : bad n k C := by
  obtain ⟨a,u,hu,rfl⟩ := h
  exact ⟨(copy_card B a hu).trans hb.1,copy_free hb.2.1 _ hu,
    by rw [copy_values,copy_card _ _ hu]; exact hb.2.2⟩

lemma normalize {a d : ZMod p} (hd : d ≠ 0) (ha : a ∈ B) (hb : a+d ∈ B) :
    ∃ C, Similar B C ∧ 0 ∈ C ∧ 1 ∈ C ∧ (a+d+d+d ∈ B → 3 ∈ C) ∧
    ∀ t, r C t = r B (t*d) := by
  let u := d⁻¹
  have hu : u ≠ 0 := inv_ne_zero hd
  have hm : u*d = 1 := inv_mul_cancel₀ hd
  refine ⟨copy B (-(u*a)) u,⟨_,_,hu,rfl⟩,?_,?_,?_,?_⟩
  · exact mem_image.mpr ⟨a,ha,by simp [move]⟩
  · exact mem_image.mpr ⟨a+d,hb,by simp [move,mul_add,hm]⟩
  · intro hc
    refine mem_image.mpr ⟨_,hc,?_⟩
    simp only [move,mul_add,hm]
    ring
  · intro t
    exact move_r _ _ hu (by rw [mul_left_comm,hm,mul_one])

lemma through_three (h : Free B) (h2 : Double (ZMod p)) {d : ZMod p} (hd : d ≠ 0)
    (hm : B.card < 2*(r B d + r B (d+d))) :
    ∃ C, Similar B C ∧ 0 ∈ C ∧ 1 ∈ C ∧ 3 ∈ C ∧
      r C 1 = r B d ∧ r C 2 = r B (d+d) := by
  obtain ⟨a,s,hs,ha,hb,hc⟩ := turn h hd (h2.nonzero hd) hm
  have hs0 : s ≠ 0 := by rcases hs with rfl|rfl <;> simp [hd]
  obtain ⟨C,hc',h0,h1,h3,hr⟩ := normalize hs0 ha hb
  refine ⟨C,hc',h0,h1,h3 hc,?_,?_⟩
  · rw [hr,one_mul]
    rcases hs with rfl|rfl
    · rfl
    · exact r_neg _ _
  · rw [hr,two_mul]
    rcases hs with rfl|rfl
    · rfl
    · rw [← neg_add,r_neg]

omit [Fact p.Prime] in
lemma one_more {S : Finset (ZMod p)} (hs : S ⊆ B) (hc : B.card = S.card+1) :
    ∃ t, B = insert t S := by
  have ht : (B \ S).card = 1 := by rw [card_sdiff_of_subset hs]; omega
  obtain ⟨t,ht⟩ := card_eq_one.mp ht
  exact ⟨t, by rw [← singleton_union, ← ht, sdiff_union_of_subset hs]⟩

lemma has_edge {d : ZMod p} (hd : 0 < r B d) : ∃ x ∈ B, x+d ∈ B := by
  simpa only [r,card_pos,Finset.Nonempty,mem_filter] using hd

lemma another {d a : ZMod p} (hd : 2 ≤ r B d) :
    ∃ x ∈ B, x+d ∈ B ∧ x ≠ a := by
  have hh : ¬ tails B d ⊆ {a} := by
    intro hs
    have := card_le_card hs
    rw [card_singleton] at this
    exact (show ¬ r B d ≤ 1 by omega) this
  obtain ⟨x,hx,hne⟩ := not_subset.mp hh
  exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,by simpa using hne⟩

lemma rotate {a : ZMod p} :
    Similar B (B.image (fun v => a-v)) := by
  refine ⟨a,-1,by simp,?_⟩
  unfold copy
  apply image_congr
  intro x _
  simp [move, sub_eq_add_neg]

end Reflection
