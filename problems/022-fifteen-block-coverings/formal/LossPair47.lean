import Moment47

open Finset
namespace Stars15.Wide.Loss

-- Incidence identities including repeated intersections.
/-- An ordered pair contributes once at each common site in the chosen set. -/
private theorem pair_stars (A : Family) (u : Edge) (w : Edge → Edge → ℕ) :
    (∑ x ∈ u, ∑ p ∈ star A x, ∑ q ∈ star A x, w p q) =
      ∑ p ∈ A, ∑ q ∈ A, (u ∩ (p ∩ q)).card * w p q := by
  calc
    _ = ∑ x ∈ u, ∑ p ∈ A, ∑ q ∈ A, if x ∈ p ∩ q then w p q else 0 := by
      apply sum_congr rfl
      intro x _
      rw [star, sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases h : x ∈ p
      · simp [h, sum_filter]
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [← sum_filter, show u.filter (fun x => x ∈ p ∩ q) = u ∩ (p ∩ q) by ext x; simp]
      simp

private theorem pair_count (B : Family) :
    2 * (B.card - 1) ≤ ∑ p ∈ B, ∑ q ∈ B, if p = q then 0 else 1 := by
  have row (p : Edge) (hp : p ∈ B) :
      (∑ q ∈ B, if p = q then 0 else 1) = B.card - 1 := by
    rw [← sum_erase_add B (fun q => if p = q then 0 else 1) hp]
    simp only [ite_true, add_zero]
    calc
      _ = ∑ _q ∈ B.erase p, 1 := sum_congr rfl fun q hq => ite_eq_right (mem_erase.mp hq).1.symm
      _ = _ := by simp [card_erase_of_mem hp]
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul]
  by_cases h : 2 ≤ B.card
  · exact Nat.mul_le_mul_right _ h
  · rw [show B.card - 1 = 0 by omega, mul_zero, mul_zero]

/-- Repeated off-center slots are bounded by the ordered extra contacts in a star. -/
theorem star_lost (A : Family) (x : Site) : 2 * lost A x ≤ ordered (star A x) := by
  let w (p q : Edge) : ℕ := if p = q then 0 else 1
  rw [lost, mul_sum]
  calc
    _ ≤ ∑ y ∈ univ.erase x, ∑ p ∈ star (star A x) y, ∑ q ∈ star (star A x) y, w p q :=
      sum_le_sum fun y _ => pair_count (star (star A x) y)
    _ = _ := by
      rw [pair_stars, ordered]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      have hx : x ∈ p ∩ q := mem_inter.mpr ⟨(mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
      have he : univ.erase x ∩ (p ∩ q) = (p ∩ q).erase x := by
        ext y
        simp
      rw [he,card_erase_of_mem hx]
      by_cases h : p = q <;> simp [w,extra,h]

theorem bound_lost (A : Family) (m : ℕ)
    (h : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → (p ∩ q).card ≤ m) :
    2 * (∑ x, lost A x) ≤ m * ordered A := by
  calc
    _ ≤ ∑ x, ordered (star A x) := by rw [mul_sum]; exact sum_le_sum fun x _ => star_lost A x
    _ = ∑ p ∈ A, ∑ q ∈ A, (p ∩ q).card * extra p q := by
      simpa only [ordered,univ_inter] using pair_stars A univ extra
    _ ≤ _ := by
      rw [ordered,mul_sum]
      apply sum_le_sum
      intro p hp
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      by_cases he : p = q
      · simp [extra,he]
      exact Nat.mul_le_mul_right _ (h p hp q hq he)



private def chargeOn (A : Family) (p q : Edge) :=
  if p ∈ A ∧ q ∈ A then extra p q else 0

private theorem charge_sum (A B : Family) (sub : B ⊆ A) :
    (∑ p ∈ A, ∑ q ∈ A, chargeOn B p q) = ordered B := by
  have eq : A.filter (fun p => p ∈ B) = B := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr sub]
  have row (p : Edge) (_ : p ∈ A) :
      (∑ q ∈ A, chargeOn B p q) = if p ∈ B then ∑ q ∈ B, extra p q else 0 := by
    by_cases hp : p ∈ B <;> simp [chargeOn,hp,inter_eq_right.mpr sub]
  rw [sum_congr rfl row,← sum_filter,eq,ordered]

/-- If neither star contains both members of P, ordered weights for
P and the two stars fit the full budget after removing the overlap. -/
private theorem union_charge (A P X Y : Family) (sp : P ⊆ A) (sx : X ⊆ A) (sy : Y ⊆ A)
    (avoid : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ (p ∈ X ∧ q ∈ X) ∧ ¬ (p ∈ Y ∧ q ∈ Y)) :
    ordered P + ordered X + ordered Y ≤ ordered A + ordered (X ∩ Y) := by
  rw [← charge_sum A P sp,← charge_sum A X sx,← charge_sum A Y sy,
    ← charge_sum A (X ∩ Y) (inter_subset_left.trans sx)]
  unfold ordered
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro q _
  by_cases same : p = q
  · subst q
    simp [chargeOn,extra]
  by_cases both : p ∈ P ∧ q ∈ P
  · obtain ⟨ap,bp⟩ := avoid p both.1 q both.2 same
    rw [chargeOn,ite_eq_left both,chargeOn,ite_eq_right ap,chargeOn,ite_eq_right bp]
    omega
  rw [chargeOn,ite_eq_right both,zero_add]
  by_cases xx : p ∈ X ∧ q ∈ X
  · by_cases yy : p ∈ Y ∧ q ∈ Y
    · simp [chargeOn,xx.1,xx.2,yy.1,yy.2]
    rw [chargeOn,ite_eq_left xx,chargeOn,ite_eq_right yy]
    omega
  rw [chargeOn,ite_eq_right xx,zero_add]
  unfold chargeOn
  split <;> omega

theorem charge_bound (A : Family) (a b : Edge) (ha : a ∈ A) (hb : b ∈ A)
    (ab : a ≠ b) (tr : 3 ≤ (a ∩ b).card)
    (x y : Site) (hx : x ∉ a ∩ b) (hy : y ∉ a ∩ b) :
    4 + ordered (star A x) + ordered (star A y) ≤
      ordered A + ordered (star A x ∩ star A y) := by
  have sub : ({a,b} : Family) ⊆ A := by simp [insert_subset_iff,ha,hb]
  have cost : 4 ≤ ordered ({a,b} : Family) := by
    simp only [ordered,sum_pair ab,extra,ite_eq_right ab,ite_eq_right ab.symm,
      ite_true,inter_comm b a]
    omega
  have off (t : Site) (ht : t ∉ a ∩ b) (p : Edge) (hp : p ∈ ({a,b} : Family))
      (q : Edge) (hq : q ∈ ({a,b} : Family)) (ne : p ≠ q) :
      ¬ (p ∈ star A t ∧ q ∈ star A t) := by
    rintro ⟨u,v⟩
    have tp := (mem_filter.mp u).2
    have tq := (mem_filter.mp v).2
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
      first | exact ne rfl | exact ht (mem_inter.mpr ⟨tp,tq⟩) | exact ht (mem_inter.mpr ⟨tq,tp⟩)
  exact (Nat.add_le_add_right (Nat.add_le_add_right cost _) _).trans
    (union_charge A _ _ _ sub (filter_subset _ _) (filter_subset _ _)
      (fun p hp q hq ne => ⟨off x hx p hp q hq ne,off y hy p hp q hq ne⟩))

theorem extra_four (M : Family) (exactly : ordered M = 4)
    (pairs : ∀ p ∈ M, ∀ q ∈ M, 2 ≤ (p ∩ q).card) :
    ∃ p ∈ M, ∃ q ∈ M, p ≠ q ∧ 3 ≤ (p ∩ q).card := by
  by_contra! none
  have row (p : Edge) (hp : p ∈ M) : (∑ q ∈ M, extra p q) = M.card-1 := by
    rw [← sum_erase_add M (fun q => extra p q) hp,
      show extra p p = 0 by simp [extra],add_zero]
    calc
      _ = ∑ _q ∈ M.erase p, 1 := by
        apply sum_congr rfl
        intro q hq
        obtain ⟨ne,h⟩ := mem_erase.mp hq
        have hi := none p hp q h ne.symm
        have lo := pairs p hp q h
        rw [extra,ite_eq_right ne.symm]
        omega
      _ = _ := by simp [card_erase_of_mem hp]
  rw [ordered,sum_congr rfl row,sum_const,smul_eq_mul] at exactly
  by_cases h : M.card ≤ 2
  · have := Nat.mul_le_mul h (show M.card - 1 ≤ 1 by omega)
    omega
  have := Nat.mul_le_mul (show 3 ≤ M.card by omega) (show 2 ≤ M.card-1 by omega)
  omega

end Stars15.Wide.Loss
