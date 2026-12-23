module

public import Lemma030.Moments
public import Lemma030.Arrows

@[expose] public section

/-!
All sums run over actual nonzero differences, even for an infinite group.
An injective dilation can only decrease the sum of a nonnegative weight
vanishing at zero. The weight 2nx - x² cancels the squared terms.
-/

namespace Reflection
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset G}

def Double (G : Type*) [AddCommGroup G] : Prop := Function.Injective (fun d : G => d+d)

def Triple (G : Type*) [AddCommGroup G] : Prop := Function.Injective (fun d : G => d+d+d)

omit [DecidableEq G] in
lemma Double.nonzero (h : Double G) {d : G} (hd : d ≠ 0) : d+d ≠ 0 :=
  fun he => hd (h (by simpa using he : d + d = 0 + 0))

omit [DecidableEq G] in
lemma Triple.nonzero (h : Triple G) {d : G} (hd : d ≠ 0) : d+d+d ≠ 0 :=
  fun he => hd (h (by simpa using he : d + d + d = 0 + 0 + 0))

lemma change_scale (B : Finset G) (w : ℕ → ℕ) (hw : w 0 = 0)
    (u : G → G) (hi : Function.Injective u) (hz : u 0 = 0) :
    ∑ d ∈ D B, w (r B (u d)) ≤ ∑ d ∈ D B, w (r B d) := by
  let S := (D B).image u
  let g := fun d => w (r B d)
  calc
    _ = ∑ d ∈ S, g d := (sum_image hi.injOn).symm
    _ ≤ ∑ d ∈ S ∪ D B, g d := sum_le_sum_of_subset (subset_union_left)
    _ = _ := by
      symm
      apply sum_subset subset_union_right
      intro d hd hn
      obtain ⟨a, ha, rfl⟩ := mem_image.mp ((mem_union.mp hd).resolve_right hn)
      have hne : u a ≠ 0 := fun e => (mem_D.mp ha).1 (hi (e.trans hz.symm))
      have he : r B (u a) = 0 := Nat.eq_zero_of_not_pos fun hp => hn (mem_D.mpr ⟨hne,hp⟩)
      exact (congrArg w he).trans hw

lemma second_comparison (h2 : Double G) (B : Finset G) :
    E B ≤ X B ∧ (E B = X B → ∀ d ∈ D B, r B d = r B (d+d)) := by
  have hi := change_scale B (fun x => x^2) (by rfl) (fun d => d+d) h2 (zero_add _)
  have hw : ∀ d ∈ D B, 2*(r B d*r B (d+d)) ≤ r B d^2 + r B (d+d)^2 := by
    intro d _
    rw [← mul_assoc]
    exact two_mul_le_add_sq _ _
  have hs := sum_le_sum hw
  rw [← mul_sum, sum_add_distrib] at hs
  unfold X E
  constructor
  · omega
  · intro he d hd
    have hh : ∑ d ∈ D B, 2*(r B d*r B (d+d)) =
        ∑ d ∈ D B, (r B d^2 + r B (d+d)^2) := by
      rw [← mul_sum, sum_add_distrib]
      omega
    have hc := (sum_eq_sum_iff_of_le hw).mp hh d hd
    rcases lt_trichotomy (r B d) (r B (d+d)) with h|h|h
    · nlinarith
    · exact h
    · nlinarith

private def weight (n x : ℕ) := 2*n*x - x^2

private lemma numeric (n x y z : ℕ) (h : 2*(x+y) ≤ n+z) :
    12*(x*y) ≤ weight n x + weight n y + 2*z^2 := by
  have hh : 12*(x*y) + x^2 + y^2 ≤ 2*n*x + 2*n*y + 2*z^2 := by
    nlinarith only [Nat.mul_le_mul_right (x+y) h, two_mul_le_add_sq x y,
      two_mul_le_add_sq x z, two_mul_le_add_sq y z]
  unfold weight
  omega

private lemma balanced {a b : ℕ} (h : 2*a*b = a^2+b^2) : b = a := by
  rcases lt_trichotomy b a with h'|h'|h'
  · nlinarith only [h,h']
  · exact h'
  · nlinarith only [h,h']

private lemma local_rigidity (n x y z : ℕ) (h : 2*(x+y) ≤ n+z)
    (hx : x ≤ n) (hy : y ≤ n) (hp : 0 < x)
    (he : 12*(x*y) = weight n x + weight n y + 2*z^2) :
    3*x = n ∧ y = x ∧ z = x := by
  have h1 : weight n x + x^2 = 2*n*x := Nat.sub_add_cancel (by nlinarith)
  have h2 : weight n y + y^2 = 2*n*y := Nat.sub_add_cancel (by nlinarith)
  have hm := Nat.mul_le_mul_right (x+y) h
  have hxy := two_mul_le_add_sq x y
  have hxz := two_mul_le_add_sq x z
  have hyz := two_mul_le_add_sq y z
  have hxy' : y = x := balanced (by linarith only [h1,h2,hm,he,hxy,hxz,hyz])
  subst y
  have hxz' : z = x := balanced (by linarith only [h1,hm,he,hxz])
  subst z
  refine ⟨?_,rfl,rfl⟩
  apply Nat.eq_of_mul_eq_mul_right hp
  linarith only [he,h1]

theorem rigid (h : Free B) (h2 : Double G) (h3 : Triple G) :
    3*E B ≤ B.card * mass B ∧
    (3*E B = B.card * mass B → ∀ d ∈ D B, 3*r B d = B.card ∧
      r B (d+d) = r B d ∧ r B (d+d+d) = r B d) := by
  let w := weight B.card
  have hsum : ∑ d ∈ D B, w (r B d) + ∑ d ∈ D B, r B d^2 =
      2*B.card * mass B := by
    rw [← sum_add_distrib, ← r_mass, mul_sum]
    refine sum_congr rfl fun d hd => Nat.sub_add_cancel ?_
    have := half h (mem_D.mp hd).1
    nlinarith
  have hy := change_scale B w (by simp [w, weight]) (fun d => d+d) h2 (zero_add _)
  have hz := change_scale B (fun x => x^2) (by rfl) (fun d => d+d+d) h3 (by simp)
  have hp : ∀ d ∈ D B, 12*(r B d*r B (d+d)) ≤
      w (r B d) + w (r B (d+d)) + 2*r B (d+d+d)^2 := by
    intro d hd
    have hn := (mem_D.mp hd).1
    exact numeric _ _ _ _ (chain h hn (h2.nonzero hn))
  have hs := sum_le_sum hp
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum] at hs
  unfold E
  rw [mul_assoc] at hsum
  refine ⟨by omega, ?_⟩
  intro he d hd
  have heq : ∑ d ∈ D B, 12*(r B d*r B (d+d)) =
      ∑ d ∈ D B, (w (r B d) + w (r B (d+d)) + 2*r B (d+d+d)^2) := by
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
    omega
  obtain ⟨hn,hp'⟩ := mem_D.mp hd
  have hx := half h hn
  have hy' := half h (h2.nonzero hn)
  exact local_rigidity _ _ _ _ (chain h hn (h2.nonzero hn)) (by omega) (by omega)
    hp' ((sum_eq_sum_iff_of_le hp).mp heq d hd)

theorem correlation (h : Free B) (h2 : Double G) (h3 : Triple G) :
    3*E B ≤ B.card * mass B := (rigid h h2 h3).1

theorem quantitative (h : Free B) (h2 : Double G) (h3 : Triple G) :
    3 * mass B ≤ (B.card+3)*(off B).card := by
  by_cases ht : mass B = 0
  · simp [ht]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero ht)
  have hp := Nat.mul_le_mul_left (off B).card (correlation h h2 h3)
  nlinarith only [cauchy h, hp]

end Reflection
