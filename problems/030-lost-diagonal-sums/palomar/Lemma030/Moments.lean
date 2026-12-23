module

public import Lemma030.Reflection

@[expose] public section

/-!
First and second moments computed on the original pairs. In particular,
the off-diagonal second moment is exactly the mass plus the correlation E.
-/

namespace Reflection
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [AddCommGroup G] in
lemma grouped {α : Type*} {s : Finset α} {u : Finset G}
    {g : α → G} (h : ∀ a ∈ s, g a ∈ u) (w : G → ℕ) :
    ∑ t ∈ u, #{a ∈ s | g a = t} * w t = ∑ a ∈ s, w (g a) := by
  rw [← sum_fiberwise_of_maps_to h (fun a => w (g a))]
  refine sum_congr rfl fun t _ => ?_
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

private lemma r_eq (B : Finset G) (d : G) :
    r B d = #{q ∈ B ×ˢ B | q.2 - q.1 = d} := by
  unfold r
  apply card_bij' (fun a _ => (a,a+d)) (fun q _ => q.1)
  · intro a ha
    simp only [mem_filter, mem_product] at *
    exact ⟨ha,by abel⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_filter, mem_product] at *
    obtain ⟨⟨ha,hb⟩,rfl⟩ := h
    exact ⟨ha, by simpa using hb⟩
  · intros
    rfl
  · rintro ⟨a,b⟩ h
    simp only [mem_filter] at h
    simp [← h.2]

private lemma f_eq (B : Finset G) (t : G) :
    f B t = #{q ∈ B ×ˢ B | q.1 + q.1 - q.2 = t} := by
  unfold f
  apply card_bij' (fun a _ => (a,a+a-t)) (fun q _ => q.1)
  · intro a ha
    simp only [mem_filter, mem_product] at *
    exact ⟨ha,by abel⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_filter, mem_product] at *
    obtain ⟨⟨ha,hb⟩,rfl⟩ := h
    exact ⟨ha, by simpa using hb⟩
  · intros
    rfl
  · rintro ⟨a,b⟩ h
    simp only [mem_filter] at h
    simp [← h.2]

lemma diff_weight (B : Finset G) (w : G → ℕ) :
    B.card * w 0 + ∑ d ∈ D B, r B d * w d = ∑ a ∈ B, ∑ c ∈ B, w (c-a) := by
  have h : ∀ q ∈ B ×ˢ B, q.2 - q.1 ∈ insert 0 (D B) := by
    intro q hq
    by_cases hz : q.2 - q.1 = 0
    · simp [hz]
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hz,mem_image_of_mem _ hq⟩)
  have h0 : 0 ∉ D B := by simp [D]
  have hr : r B 0 = B.card := by simp [r]
  have hh := grouped (g := fun q : G × G => q.2 - q.1) h w
  simp only [← r_eq, sum_insert h0, hr, sum_product] at hh
  exact hh

lemma refl_weight (B : Finset G) (w : G → ℕ) :
    ∑ t ∈ values B, f B t * w t = ∑ a ∈ B, ∑ b ∈ B, w (a+a-b) := by
  have h : ∀ q ∈ B ×ˢ B, q.1 + q.1 - q.2 ∈ values B :=
    fun q hq => mem_image_of_mem _ hq
  have hh := grouped (g := fun q : G × G => q.1 + q.1 - q.2) h w
  simpa only [← f_eq, sum_product] using hh

lemma r_mass (B : Finset G) : ∑ d ∈ D B, r B d = mass B := by
  have h := diff_weight B (fun _ => 1)
  simp at h
  have := mass_add B
  omega

lemma first {B : Finset G} (h : Free B) : ∑ t ∈ off B, f B t = mass B := by
  have hw := refl_weight B (fun _ => 1)
  simp at hw
  have hd : ∑ t ∈ B, f B t = B.card := by
    calc
      _ = ∑ _t ∈ B, 1 := sum_congr rfl fun t ht => f_diag h ht
      _ = _ := by simp
  have hs : ∑ t ∈ off B, f B t + ∑ t ∈ B, f B t = ∑ t ∈ values B, f B t :=
    sum_sdiff (diag_sub B)
  have := mass_add B
  omega

private lemma swap (B : Finset G) (a : G) :
    ∑ b ∈ B, f B (a+a-b) = ∑ c ∈ B, r B ((c-a)+(c-a)) := by
  simp only [f, r, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  rw [show c+c-(a+a-b) = b+((c-a)+(c-a)) by abel]

lemma second {B : Finset G} (h : Free B) :
    ∑ t ∈ off B, f B t ^ 2 = mass B + E B := by
  have hw := refl_weight B (f B)
  have hd := diff_weight B (fun d => r B (d+d))
  have hr : r B 0 = B.card := by simp [r]
  have he : ∑ t ∈ values B, f B t ^ 2 = B.card * B.card + E B := by
    simp only [sq, hw, swap]
    simpa only [zero_add, hr, E] using hd.symm
  have h1 : ∑ t ∈ B, f B t ^ 2 = B.card := by
    calc
      _ = ∑ _t ∈ B, 1 := sum_congr rfl fun t ht => by rw [f_diag h ht, one_pow]
      _ = _ := by simp
  have hs : ∑ t ∈ off B, f B t ^ 2 + ∑ t ∈ B, f B t ^ 2 =
      ∑ t ∈ values B, f B t ^ 2 := sum_sdiff (diag_sub B)
  have := mass_add B
  omega

lemma cauchy {B : Finset G} (h : Free B) :
    mass B ^ 2 ≤ (off B).card * (mass B + E B) := by
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, Nat.cast_id, mul_one, first h, second h]
    using sum_mul_sq_le_sq_mul_sq (off B) (fun _ => (1 : ℕ)) (f B)

lemma discrete {B : Finset G} (h : Free B) (k : ℕ) :
    (2*k+1)*mass B ≤ mass B + E B + (off B).card*(k*(k+1)) := by
  have hi : ∀ t ∈ off B, (2*k+1)*f B t ≤ f B t ^ 2 + k*(k+1) := by
    intro t _
    rcases le_or_gt (f B t) k with h'|h'
    · nlinarith
    · nlinarith
  have hh := sum_le_sum hi
  rw [← mul_sum, first h, sum_add_distrib, second h, sum_const, smul_eq_mul] at hh
  exact hh

end Reflection
