module

public import Lemma030.Diagonal
public import Lemma030.ExtremalShapes

@[expose] public section

/-! Forbidding equal inputs. Sharpness, the reverse construction,
and exact equality cases. -/

namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}

def upper (p : ℕ) : Finset (ZMod p) := insert 17 (seed p)

lemma seed_facts : (seed 19).card = 6 ∧ Free (seed 19) ∧
    (values (seed 19)).card = 18 ∧
    (off (seed 19))ᶜ = upper 19 ∧ (upper 19).card = 7 ∧
    loss (seed 19) (upper 19) = 6 ∧ loss (upper 19) (seed 19) = 6 ∧
    loss (upper 19) (upper 19) = 6 := by decide +kernel

theorem reflection_equality (hn : 5 ≤ B.card) (hf : Free B) :
    (values B).card = 3*B.card ↔ p = 19 ∧ Similar B (seed p) := by
  constructor
  · intro he
    have hs := split_card B
    by_cases h5 : B.card = 5
    · have := strict_five hf h5
      omega
    by_cases h6 : B.card = 6
    · exact class_six hf h6 (by omega)
    have := above_six hf (by omega)
    omega
  · rintro ⟨rfl,a,u,hu,hc⟩
    have h1 := seed_facts.1
    have h2 := seed_facts.2.2.1
    rw [← hc,copy_card _ _ hu] at h1
    rw [← hc,copy_values,copy_card _ _ hu] at h2
    omega

theorem pair_strict (he : 4 ≤ loss A B) :
    3*(loss A B*(loss A B-1)) < (loss A B+3)*(p-(A ∪ B).card) := by
  have hc := loss_le A B
  have hp := p_card (centres A B)
  have h2 := double_prime (p := p) (by omega)
  rw [loss_eq _ _ h2]
  have hq := capacity A B
  exact (strict_quantitative (centres_free _ _ h2) (by omega)).trans_le
    (Nat.mul_le_mul_left _ (by omega))

theorem pair_large (he : 7 ≤ loss A B) : (A ∪ B).card + 2*loss A B < p := by
  have hc := loss_le A B
  have hp := p_card (centres A B)
  have h2 := double_prime (p := p) (by omega)
  have hq := capacity A B
  have := above_six (centres_free A B h2) (by omega)
  omega

theorem realise (hf : Free B) (hp : 2 < p) :
    B ⊆ (off B)ᶜ ∧ loss (off B)ᶜ B = B.card ∧
      p - ((off B)ᶜ ∪ B).card = (off B).card := by
  have hs : B ⊆ (off B)ᶜ := fun _ hx => mem_compl.mpr fun he => (mem_sdiff.mp he).2 hx
  have hc : centres (off B)ᶜ B = B := by
    apply Subset.antisymm ((centres_sub _ _).trans inter_subset_right)
    intro t ht
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨hs ht,ht⟩,?_⟩
    intro he
    obtain ⟨⟨a,b⟩,hab,hv⟩ := mem_image.mp he
    obtain ⟨hab,hn⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    change a ≠ b at hn
    change a+b = t+t at hv
    have he' : a = t+t-b := eq_sub_of_add_eq hv
    apply mem_compl.mp ha
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨(t,b),mem_product.mpr ⟨ht,hb⟩,he'.symm⟩,?_⟩
    exact fun ha' => hn ((hf _ ha' _ ht _ hb hv).trans
      (hf _ hb _ ht _ ha' ((add_comm b a).trans hv)).symm)
  rw [loss_eq _ _ (double_prime hp),hc,union_eq_left.mpr hs,card_compl,ZMod.card]
  have := p_card (off B)
  exact ⟨hs,rfl,by omega⟩

lemma copy_sums (A B : Finset (ZMod p)) (a u : ZMod p) :
    sums (copy A a u) (copy B a u) = copy (sums A B) (a+a) u := by
  ext t
  simp only [sums,copy,mem_image,mem_product,Prod.exists]
  constructor
  · rintro ⟨_,_,⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,rfl⟩
    exact ⟨_,⟨x,y,⟨hx,hy⟩,rfl⟩,by unfold move; ring⟩
  · rintro ⟨_,⟨x,y,⟨hx,hy⟩,rfl⟩,rfl⟩
    exact ⟨_,_,⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,by unfold move; ring⟩

lemma copy_restricted (A B : Finset (ZMod p)) (a : ZMod p) {u : ZMod p} (hu : u ≠ 0) :
    restricted (copy A a u) (copy B a u) = copy (restricted A B) (a+a) u := by
  ext t
  simp only [restricted,copy,mem_image,mem_filter,mem_product,Prod.exists]
  constructor
  · rintro ⟨_,_,⟨⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,hn⟩,rfl⟩
    exact ⟨_,⟨x,y,⟨⟨hx,hy⟩,fun e => hn (e ▸ rfl)⟩,rfl⟩,by unfold move; ring⟩
  · rintro ⟨_,⟨x,y,⟨⟨hx,hy⟩,hn⟩,rfl⟩,rfl⟩
    exact ⟨_,_,⟨⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,(inj_move a hu).ne hn⟩,by unfold move; ring⟩

lemma copy_loss (A B : Finset (ZMod p)) (a : ZMod p) {u : ZMod p} (hu : u ≠ 0) :
    loss (copy A a u) (copy B a u) = loss A B := by
  rw [loss,copy_sums,copy_restricted _ _ _ hu,copy_card _ _ hu,copy_card _ _ hu]
  rfl

lemma copy_union (A B : Finset (ZMod p)) (a u : ZMod p) :
    copy (A ∪ B) a u = copy A a u ∪ copy B a u := image_union _ _

lemma copy_off (B : Finset (ZMod p)) (a : ZMod p) {u : ZMod p} (hu : u ≠ 0) :
    copy (off B) a u = off (copy B a u) := by
  rw [off,off,copy_values]
  exact image_sdiff _ _ (inj_move _ hu)

end Reflection
