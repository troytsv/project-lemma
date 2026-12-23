module

public import Lemma030.SmallBounds

@[expose] public section

/-!
Each nontrivial parallelogram contributes eight to X minus the mass.
We prove the congruence by grouping ordered pairs by their sum.
-/

namespace Reflection
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset G}

private lemma c_eq (B : Finset G) (t : G) :
    c B t = #{q ∈ B ×ˢ B | q.1 + q.2 = t} := by
  unfold c partners
  apply card_bij' (fun a _ => (a,t-a)) (fun q _ => q.1)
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

lemma sum_weight (B : Finset G) (w : G → ℕ) :
    ∑ t ∈ sums B B, c B t * w t = ∑ a ∈ B, ∑ b ∈ B, w (a+b) := by
  have h : ∀ q ∈ B ×ˢ B, q.1 + q.2 ∈ sums B B :=
    fun q hq => mem_image_of_mem _ hq
  have hh := grouped (g := fun q : G × G => q.1 + q.2) h w
  simpa only [← c_eq, sum_product] using hh

private lemma c_square (B : Finset G) :
    ∑ t ∈ sums B B, c B t * c B t = B.card*B.card + X B := by
  have hw := diff_weight B (r B)
  rw [show r B 0 = B.card by simp [r]] at hw
  rw [sum_weight]
  simp only [X, sq, hw]
  refine sum_congr rfl fun b _ => ?_
  simp only [c, partners, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← r_neg]
  simp only [r, card_filter]
  exact sum_congr rfl fun a _ => by rw [show b+a-v = a+ -(v-b) by abel]

private def one (x : ℕ) := if x = 1 then 1 else 0

private lemma c_unique (h : Free B) :
    ∑ t ∈ sums B B, c B t * one (c B t) = B.card := by
  rw [sum_weight B (fun t => one (c B t))]
  have he : ∀ b ∈ B, ∑ v ∈ B, one (c B (b+v)) = 1 := by
    intro b hb
    rw [sum_eq_single_of_mem b hb]
    · rw [c_diag h hb]
      rfl
    · intro v hv hn
      obtain ⟨m,hm⟩ := c_even h hb hv hn
      unfold one
      rw [ite_eq_right (by omega)]
  simpa using sum_congr (s₁ := B) (s₂ := B) rfl he

private lemma contrib (x : ℕ) (hx : x = 1 ∨ Even x) :
    x*x + x * one x = 2*x + 8*((x*x - 2*x)/8) := by
  rcases hx with rfl | ⟨m,rfl⟩
  · rfl
  rw [show one (m+m) = 0 by unfold one; split <;> omega, mul_zero, add_zero]
  by_cases hm : m = 0
  · subst m
    rfl
  obtain ⟨a,ha⟩ : ∃ a : ℕ, m = 2*a+1 ∨ m = 2*a+2 := ⟨(m-1)/2,by omega⟩
  rcases ha with rfl|rfl
  · have ht : ∀ k : ℕ, (2*k+1+(2*k+1))*(2*k+1+(2*k+1)) =
        2*(2*k+1+(2*k+1)) + 8*(k*(2*k+1)) := by intro k; ring
    rw [ht]
    omega
  · have ht : ∀ k : ℕ, (2*k+2+(2*k+2))*(2*k+2+(2*k+2)) =
        2*(2*k+2+(2*k+2)) + 8*((k+1)*(2*k+1)) := by intro k; ring
    rw [ht]
    omega

theorem mod_eight (h : Free B) : ∃ q : ℕ, X B = mass B + 8*q := by
  have hw := sum_weight B (fun _ => 1)
  simp at hw
  have hi : ∀ t ∈ sums B B, c B t = 1 ∨ Even (c B t) := by
    intro t ht
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    by_cases hn : b = a
    · subst b
      exact Or.inl (c_diag h ha)
    · exact Or.inr (c_even h ha hb hn)
  have hs := sum_congr (s₁ := sums B B) rfl (fun t ht => contrib _ (hi t ht))
  rw [sum_add_distrib, c_square, c_unique h, sum_add_distrib, ← mul_sum,
    ← mul_sum, hw] at hs
  have := mass_add B
  exact ⟨∑ t ∈ sums B B, (c B t * c B t - 2*c B t)/8, by omega⟩

theorem seven_strict (h : Free B) (h2 : Double G) (h3 : Triple G) (hn : B.card = 7) :
    15 ≤ (off B).card := by
  obtain ⟨m,hp,hq⟩ := seven_bounds h h2 h3 hn
  obtain ⟨q,hr⟩ := mod_eight h
  have hx : X B ≤ B.card*14 := pack_bound h (K := 4) (by omega) (by omega)
  have hm : mass B = 42 := by rw [mass,hn]
  have hd := discrete h 2
  omega

end Reflection
