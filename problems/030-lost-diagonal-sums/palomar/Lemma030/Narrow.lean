module

public import Lemma030.Equality

@[expose] public section

/-! A hypothetical endpoint failure. A missing sum excludes a whole
translate of the reflected smaller summand. -/
namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}

structure Narrow (A B : Finset (ZMod p)) : Prop where
  sub : B ⊆ A
  free : Free B
  avoids : Disjoint (off B) A
  size : A.card + 2*B.card = p+1
  near : (sums A B).card+1 = p

lemma narrow (hn : 3 ≤ B.card) (hk : A.card + 2*B.card ≤ p+1)
    (ht : (restricted A B).card ≤ A.card + B.card - 2)
    (hs : p < (sums A B).card+2) : Narrow A B := by
  have hl := loss_right A B
  have hi : loss A B = B.card := by unfold loss at *; omega
  have h2 := double_prime (p := p) (by omega)
  have hx := centres_sub A B
  have he : centres A B = B :=
    eq_of_subset_of_card_le (hx.trans inter_subset_right) (by rw [← loss_eq _ _ h2,hi])
  have hf := centres_free A B h2
  have hq := avoids_union A B
  rw [he] at hf hx hq
  unfold loss at hi
  exact ⟨hx.trans inter_subset_left,hf,hq.mono_right subset_union_left,by omega,by omega⟩

lemma Narrow.transfer (h : Narrow A B) (hc : Similar B C) :
    ∃ X, Narrow X C := by
  obtain ⟨a,u,hu,rfl⟩ := hc
  have ha := copy_disjoint h.avoids a hu
  rw [copy_off _ _ hu] at ha
  exact ⟨copy A a u,image_mono _ h.sub,copy_free h.free _ hu,ha,
    by rw [copy_card _ _ hu,copy_card _ _ hu]; exact h.size,
    by rw [copy_sums,copy_card _ _ hu]; exact h.near⟩

lemma Narrow.cut (h : Narrow A B) : (off B).card < 2*B.card := by
  have := p_card (off B ∪ A)
  rw [card_union_of_disjoint h.avoids] at this
  have := h.size
  omega

lemma low_edge (h : Free B) (hn : 3 ≤ B.card) (hl : (off B).card < 2*B.card) :
    ∃ d, d ≠ 0 ∧ 0 < r B d ∧ 0 < r B (d+d) := by
  have hm : 2*B.card ≤ mass B := by
    unfold mass
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have := discrete h 1
  obtain ⟨d,hd,ht⟩ := double_edge (B := B) (by omega)
  exact ⟨d,(mem_D.mp hd).1,(mem_D.mp hd).2,ht⟩

def wall (B : Finset (ZMod p)) (m : ZMod p) :=
  off B ∪ B.image (fun b => m-b)

lemma Narrow.missing (h : Narrow A B) :
    ∃ m, m ∉ sums B B ∧ (wall B m).card < 2*B.card := by
  have hh := h.near
  have nh : ¬ (univ : Finset (ZMod p)) ⊆ sums A B := fun hs => by
    have := card_le_card hs
    rw [card_univ,ZMod.card] at this
    omega
  obtain ⟨m,_,hm⟩ := not_subset.mp nh
  refine ⟨m,?_,?_⟩
  · intro he
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    exact hm (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨h.sub hx,hy⟩,rfl⟩)
  · have hd : Disjoint (wall B m) A := by
      refine disjoint_left.mpr ?_
      intro z hw hz
      rcases mem_union.mp hw with he|he
      · exact disjoint_left.mp h.avoids he hz
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        exact hm (mem_image.mpr ⟨(m-x,x),mem_product.mpr ⟨hz,hx⟩,sub_add_cancel _ _⟩)
    have := p_card (wall B m ∪ A)
    rw [card_union_of_disjoint hd] at this
    have := h.size
    omega

end Reflection
