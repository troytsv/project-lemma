module

public import Lemma030.Expansion

@[expose] public section

/-!
The centres of the lost diagonal sums are progression-free. Every
off-diagonal reflection of two such centres misses the entire union.
-/

namespace Reflection
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def centres (A B : Finset G) :=
  {b ∈ A ∩ B | b+b ∉ restricted A B}

def loss (A B : Finset G) := (sums A B).card - (restricted A B).card

lemma restricted_sub (A B : Finset G) : restricted A B ⊆ sums A B := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨q,(mem_filter.mp hq).1,rfl⟩

lemma mem_restricted {A B : Finset G} {a b : G} (ha : a ∈ A) (hb : b ∈ B)
    (hne : a ≠ b) : a+b ∈ restricted A B :=
  mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hne⟩,rfl⟩

lemma lost_image (A B : Finset G) :
    sums A B \ restricted A B = (centres A B).image (fun b => b+b) := by
  ext t
  constructor
  · intro ht
    obtain ⟨hs,hn⟩ := mem_sdiff.mp ht
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hs
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have he : a = b := by
      by_contra he
      exact hn (mem_restricted ha hb he)
    subst b
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_inter.mpr ⟨ha,hb⟩,hn⟩,rfl⟩
  · intro ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨hm,hn⟩ := mem_filter.mp ha
    obtain ⟨ha,hb⟩ := mem_inter.mp hm
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨(a,a),mem_product.mpr ⟨ha,hb⟩,rfl⟩,hn⟩

lemma loss_le (A B : Finset G) : loss A B ≤ (centres A B).card := by
  rw [loss, ← card_sdiff_of_subset (restricted_sub A B), lost_image]
  exact card_image_le

lemma loss_eq (A B : Finset G) (h2 : Double G) : loss A B = (centres A B).card := by
  rw [loss, ← card_sdiff_of_subset (restricted_sub A B), lost_image, card_image_of_injective _ h2]

lemma centres_sub (A B : Finset G) : centres A B ⊆ A ∩ B := filter_subset _ _

lemma loss_right (A B : Finset G) : loss A B ≤ B.card :=
  (loss_le A B).trans (card_le_card ((centres_sub A B).trans inter_subset_right))

lemma centres_free (A B : Finset G) (h2 : Double G) : Free (centres A B) := by
  intro a ha b hb c hc he
  have ha' := (mem_inter.mp (centres_sub A B ha)).1
  have hc' := (mem_inter.mp (centres_sub A B hc)).2
  by_contra hn
  apply (mem_filter.mp hb).2
  rw [← he]
  apply mem_restricted ha' hc'
  intro he'
  subst c
  exact hn (h2 he)

lemma avoids_union (A B : Finset G) :
    Disjoint (off (centres A B)) (A ∪ B) := by
  apply disjoint_left.mpr
  intro t ht hu
  obtain ⟨hr,hn⟩ := mem_sdiff.mp ht
  obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp hr
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  change a+a-b = t at he
  have hes : t+b = a+a := (sub_eq_iff_eq_add.mp he).symm
  have hne : t ≠ b := fun htb => hn (htb.symm ▸ hb)
  obtain ⟨hA,hB⟩ := mem_inter.mp (centres_sub A B hb)
  apply (mem_filter.mp ha).2
  rcases mem_union.mp hu with hu|hu
  · rw [← hes]
    exact mem_restricted hu hB hne
  · rw [← hes,add_comm]
    exact mem_restricted hA hu hne.symm

variable {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}

lemma capacity (A B : Finset (ZMod p)) : (off (centres A B)).card + (A ∪ B).card ≤ p := by
  rw [← card_union_of_disjoint (avoids_union A B)]
  exact p_card _

theorem arbitrary_pair (h : 5 ≤ loss A B) : (A ∪ B).card + 2*loss A B ≤ p := by
  have hl := loss_le A B
  have hs : (centres A B).card ≤ p := p_card _
  have := growth (centres_free A B (double_prime (by omega))) (by omega)
  have := capacity A B
  omega

theorem pair_quantitative (h : 4 ≤ loss A B) :
    3*(loss A B*(loss A B-1)) ≤ (loss A B+3)*(p-(A ∪ B).card) := by
  have hl := loss_le A B
  have hs : (centres A B).card ≤ p := p_card _
  have h2 := double_prime (p := p) (by omega)
  rw [loss_eq A B h2]
  have hc := capacity A B
  exact (prime_quantitative (centres_free A B h2) (by omega)).trans
    (Nat.mul_le_mul_left _ (by omega))

theorem top (hn : 5 ≤ B.card) (hk : A.card + 2*B.card ≤ p+1)
    (ht : (restricted A B).card ≤ A.card + B.card - 2) :
    (sums A B).card + 2 ≤ p := by
  by_contra! hc
  have hl : B.card ≤ loss A B := by unfold loss; omega
  have hi := arbitrary_pair (A := A) (B := B) (by omega)
  have := card_le_card (show A ⊆ A ∪ B from subset_union_left)
  unfold loss at hi
  omega

theorem equal_boundary (hn : 5 ≤ B.card) (hp : p = 3*B.card-1)
    (ht : (restricted B B).card = 2*B.card-2) :
    (sums B B).card + 2 ≤ p := top hn (by omega) (by omega)

end Reflection
