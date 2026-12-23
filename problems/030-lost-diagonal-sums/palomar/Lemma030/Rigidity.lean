module

public import Lemma030.Congruence

@[expose] public section

/-!
Constant nonzero difference multiplicity n/3 would force n odd and
every off-diagonal sum to have exactly (n+3)/3 ordered representations.
-/

namespace Reflection
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset G}

lemma diff_mem {b v : G} (hb : b ∈ B) (hv : v ∈ B) (hn : v ≠ b) : v-b ∈ D B :=
  mem_erase.mpr ⟨sub_ne_zero.mpr hn, mem_image.mpr ⟨(b,v),mem_product.mpr ⟨hb,hv⟩,rfl⟩⟩

lemma flat_size (ho : 0 < B.card) (hr : ∀ d ∈ D B, 3*r B d = B.card) :
    (D B).card = 3*(B.card-1) := by
  have ht := sum_congr (s₁ := D B) rfl hr
  rw [← mul_sum, r_mass, mass, sum_const, smul_eq_mul] at ht
  apply Nat.eq_of_mul_eq_mul_right ho
  rw [← ht]
  ring

lemma flat_row (h : Free B) (h2 : Double G) (hr : ∀ d ∈ D B, 3*r B d = B.card)
    {b v : G} (hb : b ∈ B) (hv : v ∈ B) (hne : v ≠ b) :
    3*c B (b+v) = B.card+3 := by
  have hpos : 0 < B.card := card_pos.mpr ⟨b,hb⟩
  have hd := flat_size hpos hr
  obtain ⟨m,hm⟩ := paired (fun d => -d) neg_neg (D B) (by
    intro d hd
    obtain ⟨hn,hp⟩ := mem_D.mp hd
    exact mem_D.mpr ⟨neg_ne_zero.mpr hn,by rwa [r_neg]⟩)
    (fun d hd hn => h2.nonzero (mem_D.mp hd).1 (neg_eq_iff_add_eq_zero.mp hn))
  have hh : ∀ a ∈ B.erase b, 3*c B (b+a) ≤ B.card+3 := by
    intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    have ht := hr _ (diff_mem hb ha hne)
    obtain ⟨k,hk⟩ := c_even h hb ha hne
    have := packing h hb ha hne
    omega
  have ht : ∑ a ∈ B.erase b, 3*r B (a-b) = ∑ _a ∈ B.erase b, B.card :=
    sum_congr rfl fun a ha => hr _ (diff_mem hb (mem_erase.mp ha).2 (mem_erase.mp ha).1)
  have hsum : ∑ a ∈ B.erase b, 3*c B (b+a) = ∑ _a ∈ B.erase b, (B.card+3) := by
    rw [← mul_sum, sum_const, smul_eq_mul, card_erase_of_mem hb,mul_add]
    rw [← mul_sum, sum_const, smul_eq_mul, card_erase_of_mem hb] at ht
    have := row h hb
    omega
  exact (sum_eq_sum_iff_of_le hh).mp hsum v (mem_erase.mpr ⟨hne,hv⟩)

theorem flat_divides (h : Free B) (h2 : Double G) (hr : ∀ d ∈ D B, 3*r B d = B.card) :
    B.card+3 ∣ 36 := by
  let w := fun t => if c B t = 1 then 0 else 3
  have hv : ∀ t ∈ sums B B, B.card+3 ∣ c B t * w t := by
    intro t ht
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    change B.card+3 ∣ c B (a+b) * w (a+b)
    unfold w
    split
    · simp
    · rename_i hn
      have hne : b ≠ a := fun e => hn (by subst b; exact c_diag h ha)
      rw [mul_comm,flat_row h h2 hr ha hb hne]
  have hw := Finset.dvd_sum hv
  have he : ∀ a ∈ B, ∑ b ∈ B, w (a+b) = (B.card-1)*3 := by
    intro a ha
    rw [← sum_erase_add _ _ ha, show w (a+a) = 0 by simp [w,c_diag h ha], add_zero]
    have hh : ∀ b ∈ B.erase a, w (a+b) = 3 := by
      intro b hb
      obtain ⟨hn,hb⟩ := mem_erase.mp hb
      obtain ⟨m,hm⟩ := c_even h ha hb hn
      exact ite_eq_right (by omega : c B (a+b) ≠ 1)
    rw [sum_congr rfl hh, sum_const, smul_eq_mul, card_erase_of_mem ha]
  rw [sum_weight, sum_congr rfl he, sum_const, smul_eq_mul, ← mul_assoc] at hw
  have hh : B.card+3 ∣ (B.card+3)*12 + B.card*(B.card-1)*3 := dvd_add (dvd_mul_right _ _) hw
  have hn := mass_add B
  unfold mass at hn
  have hid : (B.card+3)*12 + B.card*(B.card-1)*3 = 36 + (B.card+3)*(3*B.card) := by
    linarith
  rw [hid] at hh
  exact (Nat.dvd_add_iff_left (dvd_mul_right (B.card+3) (3*B.card))).mpr hh

end Reflection
