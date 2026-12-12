import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

open Finset

namespace PrimeChart

abbrev Form := ℤ × ℤ × ℤ

variable {p : ℕ}

def ev (L : Form) (x y : ZMod p) : ZMod p := (L.1 : ZMod p) + L.2.1 * x + L.2.2 * y

def sub (a b : Form) : Form := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

def scale (k : ℤ) (a : Form) : Form := (k * a.1, k * a.2.1, k * a.2.2)

def reflection (a b : Form) : Form := sub (scale 2 a) b

def det (r s : Form) : ℤ := r.2.1 * s.2.2 - r.2.2 * s.2.1

def projectX (r a : Form) : Form := sub (scale r.2.1 a) (scale a.2.1 r)

def projectY (r a : Form) : Form := sub (scale r.2.2 a) (scale a.2.2 r)

@[simp] theorem ev_sub (a b : Form) (x y : ZMod p) : ev (sub a b) x y = ev a x y - ev b x y := by
  simp only [ev, sub, Int.cast_sub]
  ring

@[simp] theorem ev_scale (k : ℤ) (a : Form) (x y : ZMod p) :
    ev (scale k a) x y = (k : ZMod p) * ev a x y := by
  simp only [ev, scale, Int.cast_mul]
  ring

@[simp] theorem ev_reflection (a b : Form) (x y : ZMod p) :
    ev (reflection a b) x y = 2 * ev a x y - ev b x y := by
  simp [reflection]

def reflectedForms (points : Finset Form) : Finset Form :=
  (points ×ˢ points).image fun q => reflection q.1 q.2

def reflected (A : Finset (ZMod p)) : Finset (ZMod p) :=
  (A ×ˢ A).image fun q => 2 * q.1 - q.2

/-- Evaluation of the formal reflection list is the full physical reflection set. -/
theorem evaluate_reflectedForms (points : Finset Form) (x y : ZMod p) :
    (reflectedForms points).image (fun L => ev L x y) =
      reflected (points.image (fun L => ev L x y)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨r, hr, he⟩ := mem_image.mp hz
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hr
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    exact mem_image.mpr ⟨(ev a x y, ev b x y),
      mem_product.mpr ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩,
      (ev_reflection a b x y).symm.trans he⟩
  · intro hz
    obtain ⟨⟨u,v⟩, huv, he⟩ := mem_image.mp hz
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨reflection a b, mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩,
      (ev_reflection a b x y).trans he⟩

/-- A small physical image forces equality of two different formal output laws. -/
theorem firstCollision {forms : Finset Form} {x y : ZMod p} {k : ℕ}
    (hsmall : (forms.image (fun L => ev L x y)).card ≤ k) (hlarge : k < forms.card) :
    ∃ a ∈ forms, ∃ b ∈ forms, a ≠ b ∧ ev (sub a b) x y = 0 := by
  obtain ⟨a, ha, b, hb, hne, he⟩ := exists_ne_map_eq_of_card_image_lt (hsmall.trans_lt hlarge)
  exact ⟨a, ha, b, hb, hne, by simp [he]⟩

/-- If the physical image is smaller than a projection image, a collision crosses projection classes. -/
theorem differentProjection {forms : Finset Form} {x y : ZMod p} {k : ℕ}
    (proj : Form → Form) (hsmall : (forms.image (fun L => ev L x y)).card ≤ k)
    (hlarge : k < (forms.image proj).card) :
    ∃ a ∈ forms, ∃ b ∈ forms, ev a x y = ev b x y ∧ proj a ≠ proj b := by
  classical
  by_contra! hcollapse
  let real := fun L : Form => ev L x y
  have hrep (z : ZMod p) : ∃ L : Form, z ∈ forms.image real → L ∈ forms ∧ real L = z := by
    by_cases hz : z ∈ forms.image real
    · obtain ⟨L, hL, hLz⟩ := mem_image.mp hz
      exact ⟨L, fun _ => ⟨hL, hLz⟩⟩
    · exact ⟨(0,0,0), fun h => (hz h).elim⟩
  choose rep hrep using hrep
  have hsurj : Set.SurjOn (proj ∘ rep) (↑(forms.image real)) (↑(forms.image proj)) := by
    intro z hz
    obtain ⟨L, hL, hLz⟩ := mem_image.mp hz
    have him : real L ∈ forms.image real := mem_image_of_mem _ hL
    obtain ⟨hm, he⟩ := hrep (real L) him
    exact ⟨real L, him, (hcollapse _ hm _ hL he).trans hLz⟩
  exact (hsmall.trans_lt hlarge).not_ge (card_le_card_of_surjOn _ hsurj)

theorem ev_projectX {r a : Form} {x y : ZMod p} (hr : ev r x y = 0) :
    ev (projectX r a) x y = (r.2.1 : ZMod p) * ev a x y := by simp [projectX, hr]

theorem ev_projectY {r a : Form} {x y : ZMod p} (hr : ev r x y = 0) :
    ev (projectY r a) x y = (r.2.2 : ZMod p) * ev a x y := by simp [projectY, hr]

theorem ev_eq_of_projectX_eq [Fact p.Prime] {r a b : Form} {x y : ZMod p}
    (hr : ev r x y = 0) (hpivot : (r.2.1 : ZMod p) ≠ 0) (h : projectX r a = projectX r b) :
    ev a x y = ev b x y := by
  apply mul_left_cancel₀ hpivot
  rw [← ev_projectX hr, ← ev_projectX hr, h]

theorem ev_eq_of_projectY_eq [Fact p.Prime] {r a b : Form} {x y : ZMod p}
    (hr : ev r x y = 0) (hpivot : (r.2.2 : ZMod p) ≠ 0) (h : projectY r a = projectY r b) :
    ev a x y = ev b x y := by
  apply mul_left_cancel₀ hpivot
  rw [← ev_projectY hr, ← ev_projectY hr, h]

private theorem projectX_zero (r a : Form) : (projectX r a).2.1 = 0 := by
  simp [projectX, sub, scale, mul_comm]

private theorem projectY_zero (r a : Form) : (projectY r a).2.2 = 0 := by
  simp [projectY, sub, scale, mul_comm]

private theorem projectX_difference (r a b : Form) :
    (projectX r a).2.2 - (projectX r b).2.2 = det r (sub a b) := by
  simp only [projectX, sub, scale, det]
  ring

private theorem projectY_difference (r a b : Form) :
    (projectY r a).2.1 - (projectY r b).2.1 = -det r (sub a b) := by
  simp only [projectY, sub, scale, det]
  ring

/-- An X-projection collision forces an independent integer row if parallel constants separate. -/
theorem nextCollisionX {forms : Finset Form} {r : Form} {x y : ZMod p} {k : ℕ}
    (hr : ev r x y = 0)
    (hsmall : (forms.image (fun L => ev L x y)).card ≤ k)
    (hlarge : k < (forms.image (projectX r)).card)
    (hsep : ∀ a ∈ forms, ∀ b ∈ forms,
      (projectX r a).2.2 = (projectX r b).2.2 → (projectX r a).1 ≠ (projectX r b).1 →
      ((projectX r a).1 : ZMod p) ≠ ((projectX r b).1 : ZMod p)) :
    ∃ a ∈ forms, ∃ b ∈ forms, ev (sub a b) x y = 0 ∧ det r (sub a b) ≠ 0 := by
  obtain ⟨a, ha, b, hb, he, hp⟩ := differentProjection (projectX r) hsmall hlarge
  refine ⟨a, ha, b, hb, by simp [he], ?_⟩
  intro hdet
  have hc : (projectX r a).2.2 = (projectX r b).2.2 := by
    exact sub_eq_zero.mp ((projectX_difference r a b).trans hdet)
  have hne : (projectX r a).1 ≠ (projectX r b).1 := by
    intro hc0
    apply hp
    exact Prod.ext hc0 (Prod.ext ((projectX_zero r a).trans (projectX_zero r b).symm) hc)
  have hev : ev (projectX r a) x y = ev (projectX r b) x y := by rw [ev_projectX hr, ev_projectX hr, he]
  simp only [ev, projectX_zero, Int.cast_zero, zero_mul, add_zero, hc] at hev
  exact hsep a ha b hb hc hne (add_right_cancel hev)

/-- A Y-projection collision forces an independent integer row if parallel constants separate. -/
theorem nextCollisionY {forms : Finset Form} {r : Form} {x y : ZMod p} {k : ℕ}
    (hr : ev r x y = 0)
    (hsmall : (forms.image (fun L => ev L x y)).card ≤ k)
    (hlarge : k < (forms.image (projectY r)).card)
    (hsep : ∀ a ∈ forms, ∀ b ∈ forms,
      (projectY r a).2.1 = (projectY r b).2.1 → (projectY r a).1 ≠ (projectY r b).1 →
      ((projectY r a).1 : ZMod p) ≠ ((projectY r b).1 : ZMod p)) :
    ∃ a ∈ forms, ∃ b ∈ forms, ev (sub a b) x y = 0 ∧ det r (sub a b) ≠ 0 := by
  obtain ⟨a, ha, b, hb, he, hp⟩ := differentProjection (projectY r) hsmall hlarge
  refine ⟨a, ha, b, hb, by simp [he], ?_⟩
  intro hdet
  have hc : (projectY r a).2.1 = (projectY r b).2.1 := by
    apply sub_eq_zero.mp
    rw [projectY_difference, hdet, neg_zero]
  have hne : (projectY r a).1 ≠ (projectY r b).1 := by
    intro hc0
    apply hp
    exact Prod.ext hc0 (Prod.ext hc ((projectY_zero r a).trans (projectY_zero r b).symm))
  have hev : ev (projectY r a) x y = ev (projectY r b) x y := by rw [ev_projectY hr, ev_projectY hr, he]
  simp only [ev, projectY_zero, Int.cast_zero, zero_mul, add_zero, hc] at hev
  exact hsep a ha b hb hc hne (add_right_cancel hev)

end PrimeChart
