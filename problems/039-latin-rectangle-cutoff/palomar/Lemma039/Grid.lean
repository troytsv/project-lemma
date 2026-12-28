module

public import Lemma039.CorePhase

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

def box (m : ℕ) : Finset (ℕ × ℕ) := range m ×ˢ range m
def content (m : ℕ) (b : ℕ × ℕ) := (b.1.gcd b.2).gcd m
def prim (m : ℕ) := (box m).filter fun b => content m b = 1
def B (m : ℕ) := (prim m).card
def scale (e : ℕ) (b : ℕ × ℕ) := (e*b.1, e*b.2)
def angleN (m a c : ℕ) (b : ℕ × ℕ) : ℝ := ((a*b.1 + c*b.2 : ℕ) : ℝ) / m

theorem mem_box {m : ℕ} {b : ℕ × ℕ} : b ∈ box m ↔ b.1 < m ∧ b.2 < m := by
  simp [box]

theorem mem_prim {m : ℕ} {b : ℕ × ℕ} :
    b ∈ prim m ↔ b ∈ box m ∧ content m b = 1 := mem_filter

theorem content_scale (e d : ℕ) (b : ℕ × ℕ) :
    content (e*d) (scale e b) = e * content d b := by
  simp only [scale, content, Nat.gcd_mul_left]

theorem scale_inj {e : ℕ} (he : 0 < e) : Function.Injective (scale e) := by
  intro b c heq
  apply Prod.ext
  · exact Nat.eq_of_mul_eq_mul_left he (congrArg Prod.fst heq)
  · exact Nat.eq_of_mul_eq_mul_left he (congrArg Prod.snd heq)

theorem scale_mem {e d : ℕ} (he : 0 < e) (b : ℕ × ℕ) :
    scale e b ∈ box (e*d) ↔ b ∈ box d := by
  simp only [mem_box, scale, Nat.mul_lt_mul_left he]

theorem fibre_scale {e : ℕ} (he : 0 < e) (d : ℕ) :
    ((box (e*d)).filter fun b => content (e*d) b = e) = (prim d).image (scale e) := by
  ext ⟨x,y⟩
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hb,hg⟩
    have hxy : e ∣ x.gcd y := hg ▸ (show content (e*d) (x,y) ∣ x.gcd y from Nat.gcd_dvd_left _ _)
    obtain ⟨z,hz⟩ := dvd_trans hxy (Nat.gcd_dvd_left _ _)
    obtain ⟨w,hw⟩ := dvd_trans hxy (Nat.gcd_dvd_right _ _)
    subst x y
    refine ⟨(z,w), mem_prim.mpr ⟨(scale_mem he _).mp hb, ?_⟩, rfl⟩
    apply Nat.eq_of_mul_eq_mul_left he
    rw [← content_scale, mul_one]
    exact hg
  · rintro ⟨b,hb,h⟩
    obtain ⟨h₁,h₂⟩ := mem_prim.mp hb
    rw [← h, content_scale, h₂, mul_one]
    exact ⟨(scale_mem he _).mpr h₁,rfl⟩

theorem split_sum {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ × ℕ → ℝ)
    (hs : ∀ e d b, 0 < e → f (e*d) (scale e b) = f d b) :
    ∑ b ∈ box m, f m b = ∑ d ∈ m.divisors, ∑ b ∈ prim d, f d b := by
  have hmem : ∀ b ∈ box m, content m b ∈ m.divisors := by
    intro b _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hm.ne'⟩
  rw [← sum_fiberwise_of_maps_to hmem (f m),
      ← Nat.sum_div_divisors m (fun d => ∑ b ∈ prim d, f d b)]
  apply sum_congr rfl
  intro e he
  have ep := Nat.pos_of_mem_divisors he
  obtain ⟨d,rfl⟩ := Nat.dvd_of_mem_divisors he
  rw [Nat.mul_div_cancel_left d ep, fibre_scale ep d, sum_image (scale_inj ep).injOn]
  exact sum_congr rfl fun b _ => hs e d b ep

theorem sum_card {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, (B d : ℝ) = (m:ℝ)^2 := by
  have h := split_sum hm (fun _ _ => 1) (fun _ _ _ _ => rfl)
  simpa only [B, sum_const, nsmul_eq_mul, mul_one, box, card_product, card_range,
    Nat.cast_mul, sq] using h.symm

theorem divisor_unique (f g : ℕ → ℝ) (heq : ∀ m, 0 < m →
    ∑ d ∈ m.divisors, f d = ∑ d ∈ m.divisors, g d) :
    ∀ m, 0 < m → f m = g m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have h := heq m hm
    rw [← Nat.cons_self_properDivisors hm.ne', sum_cons, sum_cons] at h
    have hx : ∑ d ∈ m.properDivisors, f d = ∑ d ∈ m.properDivisors, g d := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨hdvd,hlt⟩ := Nat.mem_properDivisors.mp hd
      exact ih d hlt (Nat.pos_of_dvd_of_pos hdvd hm)
    rw [hx] at h
    exact add_right_cancel h

end LatinPhase
end
