import Base47

open Finset
namespace Stars15.Wide
variable (z : Wide)

/-- Keep the difference in the second local repeat inequality at each position. -/
noncomputable def remSix (x y : Site) : ℝ :=
    (freq z.F x y : ℝ) * load (star z.F x) z.w y - load (star z.F x) z.w y +
      load (star z.F x) (fun p => 5-z.w p) y - 10*((freq z.F x y - 1 : ℕ) : ℝ)

theorem remSix_nn (x : Site) (small : z.D (star z.F x) ≤ 10) (y : Site) :
    0 ≤ z.remSix x y := by
  let A := star z.F x
  let m := freq z.F x y
  let b := load A (fun p => 5-z.w p) y
  let L := load A z.w y
  have non : 0 ≤ b := sum_nonneg fun p hp =>
    z.deficit p (z.petals_mem.mp (mem_filter.mp hp).1).1
  have le : b ≤ z.D A := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun p hp _ => z.deficit p (z.petals_mem.mp hp).1)
  have eq : b = 5 * (m : ℝ) - L := by
    unfold b L load
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  change z.D A ≤ 10 at small
  change 0 ≤ (m : ℝ)*L - L + b - 10*((m-1 : ℕ) : ℝ)
  by_cases h : m ≤ 2
  · obtain h | h | h : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    all_goals norm_num [h] at eq ⊢; linarith
  have hn : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have good : 0 ≤ 5*((m : ℝ)-1) - b := by linarith
  nlinarith only [eq,congrArg (fun a => (m : ℝ)*a) eq,
    mul_nonneg (by linarith : 0 ≤ (m : ℝ)-2) good]

theorem remSix_total (x : Site) :
    (∑ y ∈ univ.erase x, z.remSix x y) = z.repeatCost (star z.F x) +
      3*z.D (star z.F x) - 10*(lost z.F x : ℝ) := by
  simp only [remSix,lost,D,sum_sub_distrib,sum_add_distrib,← mul_sum,
    z.petals_sum,z.weighted_slots,← Nat.cast_sum]
  ring

/-- At a singleton the remainder pays the entire deficit of the sole row. -/
theorem remSix_one (x y : Site) (single : freq z.F x y = 1)
    (p : Edge) (hp : p ∈ star z.F x) (yp : y ∈ p) :
    5-z.w p ≤ z.remSix x y := by
  norm_num [remSix,single]
  rw [← sub_le_iff_le_add]
  exact single_le_sum (f := fun q => 5-z.w q)
    (fun q hq => z.deficit q (z.petals_mem.mp (mem_filter.mp hq).1).1)
    (mem_filter.mpr ⟨hp,yp⟩ : p ∈ star (star z.F x) y)

theorem subset_slots (x : Site) (A : Family) (sub : A ⊆ star z.F x) :
    (∑ y ∈ univ.erase x, deg A y) = 3*A.card := by
  have self : star A x = A :=
    filter_true_of_mem (fun p hp => (z.petals_mem.mp (sub hp)).2)
  have eq := sum_deg A (fun p hp => z.size_F (z.petals_mem.mp (sub hp)).1)
  rw [← sum_erase_add _ _ (mem_univ x),show deg A x = A.card by rw [deg,self]] at eq
  omega

theorem five_collision (x : Site) (A : Family) (sub : A ⊆ star z.F x)
    (size : A.card = 5) : ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ 1 ≤ extra p q := by
  have hit : ∃ y ∈ univ.erase x, 1 < deg A y := by
    by_contra! low
    have b := sum_le_sum low
    rw [z.subset_slots x A sub,size] at b
    norm_num [Site] at b
  obtain ⟨y,hy,many⟩ := hit
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp many
  obtain ⟨pa,yp⟩ := mem_filter.mp hp
  obtain ⟨qa,yq⟩ := mem_filter.mp hq
  have pair : 1 < (p ∩ q).card := one_lt_card.mpr
    ⟨y,mem_inter.mpr ⟨yp,yq⟩,x,mem_inter.mpr
       ⟨(z.petals_mem.mp (sub pa)).2,(z.petals_mem.mp (sub qa)).2⟩,(mem_erase.mp hy).1⟩
  refine ⟨p,pa,q,qa,ne,?_⟩
  rw [extra,ite_eq_right ne]
  omega

/-- A row with deficit over one half uses only repeated slots. -/
theorem few_large (x : Site) (lost4 : lost z.F x ≤ 4)
    (tiny : ∀ y ∈ univ.erase x, z.remSix x y ≤ 1/2) :
    ((star z.F x).filter (fun p => 1/2 < 5-z.w p)).card ≤ 2 := by
  let A := (star z.F x).filter (fun p => 1/2 < 5-z.w p)
  have sub : A ⊆ star z.F x := filter_subset _ _
  have point (y : Site) (hy : y ∈ univ.erase x) :
      deg A y ≤ 2 * (freq z.F x y - 1) := by
    have le : deg A y ≤ freq z.F x y := card_le_card (filter_subset_filter _ sub)
    by_cases one : freq z.F x y = 1
    · by_contra! fail
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (star A y).card from
        (show 0 < deg A y by omega))
      obtain ⟨ha,yp⟩ := mem_filter.mp hp
      exact (mem_filter.mp ha).2.not_ge ((z.remSix_one x y one p (sub ha) yp).trans (tiny y hy))
    omega
  have tot := sum_le_sum point
  rw [z.subset_slots x A sub,← mul_sum] at tot
  change 3*A.card ≤ 2 * lost z.F x at tot
  change A.card ≤ 2
  omega

end Stars15.Wide
