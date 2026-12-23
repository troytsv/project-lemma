module

public import Lemma031.Limits78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

/-- Removing a row erases its contacts in both directions. The count
includes all excess meetings when a pair intersects more than twice. -/
theorem ordered_erase (A : Family) (p : Edge) (hp : p ∈ A) :
    ordered A = 2 * (∑ q ∈ A, extra q p) + ordered (A.erase p) := by
  have rev : (∑ q ∈ A, extra p q) = ∑ q ∈ A, extra q p := by
    apply sum_congr rfl
    intro q _
    by_cases eq : p = q
    · subst p; rfl
    simp [extra,eq,Ne.symm eq,inter_comm]
  have rest : (∑ q ∈ A.erase p, ∑ r ∈ A, extra q r) =
      ordered (A.erase p) + ∑ q ∈ A.erase p, extra q p := by
    rw [ordered,← sum_add_distrib]
    exact sum_congr rfl fun q _ => (sum_erase_add A (fun r => extra q r) hp).symm
  have diagonal := sum_erase_add A (fun q => extra q p) hp
  rw [show extra p p = 0 by simp [extra],add_zero] at diagonal
  change (∑ q ∈ A, ∑ r ∈ A, extra q r) = _
  rw [← sum_erase_add A (fun q => ∑ r ∈ A, extra q r) hp,rest,diagonal,rev]
  omega

theorem or_zero {A : Family} (l : Linear78 A) : ordered A = 0 := by
  apply sum_eq_zero
  intro p hp
  apply sum_eq_zero
  intro q hq
  by_cases e : p = q
  · simp [extra,e]
  simp [extra,e,l p hp q hq e]

theorem col_bound (A : Family) (q : Edge) (h : q ∈ A) :
    2 * (∑ p ∈ A, extra p q) ≤ ordered A := by rw [ordered_erase A q h]; omega

theorem col_linear {A : Family} (a : A ⊆ z.F) (sm : ordered A < 2) : Linear78 A := by
  intro p hp q hq ne
  have hh := col_bound A q hq
  have un : extra p q ≤ ∑ i ∈ A, extra i q :=
    single_le_sum (f := fun i => extra i q) (fun i _ => Nat.zero_le _) hp
  exact z.cross (a hp) (a hq) ne (by omega)

theorem inc (A : Family) (q : Edge) : ∑ x ∈ q, deg A x = ∑ p ∈ A, (p ∩ q).card := by
  calc
    _ = ∑ x ∈ q, ∑ p ∈ A, if x ∈ p then 1 else 0 := by simp [deg,star]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one,inter_comm]

theorem all_deg (A : Family) : ∑ x, deg A x = ∑ p ∈ A, p.card := by simp [inc]

theorem contacts {A : Family} (a : A ⊆ z.s) {q : Edge} (hq : q ∈ z.s) (no : q ∉ A) :
    ∑ x ∈ q, deg A x = (∑ p ∈ A, extra p q) + A.card := by
  rw [inc]
  have h (p : Edge) (hp : p ∈ A) : (p ∩ q).card = extra p q + 1 := by
    have e : p ≠ q := by rintro rfl; exact no hp
    have pos := card_pos.mpr (z.hi p (a hp) q hq)
    rw [extra,ite_eq_right e]; omega
  rw [sum_congr rfl h,sum_add_distrib,sum_const,smul_eq_mul,mul_one]

theorem single_off {A : Family} {x : Site}
    (atx : ∀ p ∈ A, x ∈ p) (l : Linear78 A) (y : Site) (ne : y ≠ x) : deg A y ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨ap,yp⟩ := mem_filter.mp hp
  obtain ⟨aq,yq⟩ := mem_filter.mp hq
  by_contra dif
  apply ne
  exact card_le_one.mp (l p ap q aq dif).le y (mem_inter.mpr ⟨yp,yq⟩)
    x (mem_inter.mpr ⟨atx p ap,atx q aq⟩)

theorem high_two {A : Family} {x : Site} (a : A ⊆ star z.F x)
    (l : Linear78 A) (size : A.card = 4) (q : Edge) (hq : q ∈ z.G) (hit : x ∈ q) :
    2 ≤ ∑ p ∈ A, extra p q := by
  have sub : A ⊆ z.F := a.trans (filter_subset _ _)
  have no : q ∉ A := fun m => disjoint_left.mp z.disj_parts (sub m) hq
  have e := z.contacts (sub.trans (filter_subset _ _)) (z.high_in hq) no
  have total := sum_deg A (fun p hp => z.size_F (sub hp))
  rw [← sum_sdiff (s₁ := q) (subset_univ _)] at total
  have rest := sum_le_sum (s := (univ \ q)) fun y hy =>
    single_off (A := A) (x := x) (fun p hp => (mem_filter.mp (a hp)).2) l y
      (fun eq => (mem_sdiff.mp hy).2 (eq ▸ hit))
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin] at rest
  have := z.size_G hq
  omega

theorem transversal {A : Family} {x : Site} (a : A ⊆ star z.F x)
    (l : Linear78 A) (size : A.card = 4)
    (q : Edge) (hq : q ∈ z.F) (off : x ∉ q) (p : Edge) (hp : p ∈ A) :
    (p ∩ q).card = 1 := by
  have sub : A ⊆ z.F := a.trans (filter_subset _ _)
  have no : q ∉ A := fun m => off (mem_filter.mp (a m)).2
  have e := z.contacts (sub.trans (filter_subset _ _)) (z.in_s hq) no
  have tot := sum_le_sum (s := q) fun y hy =>
    single_off (A := A) (x := x) (fun i hi => (mem_filter.mp (a hi)).2) l y
      (fun eq => off (eq ▸ hy))
  rw [sum_const,smul_eq_mul,mul_one,z.size_F hq] at tot
  have u : extra p q ≤ ∑ i ∈ A, extra i q :=
    single_le_sum (f := fun i => extra i q) (fun i _ => Nat.zero_le _) hp
  exact z.cross (sub hp) hq (by rintro rfl;exact no hp) (by omega)

theorem misses_off {A : Family} {x : Site} (a : A ⊆ star z.F x)
    (l : Linear78 A) (size : A.card = 4) {m : ℕ}
    (t : 4 + deg z.F x + m ≤ z.F.card) :
    Misses (z.F \ star z.F x) m := by
  intro B b h
  have ao : A ⊆ z.F := a.trans (filter_subset _ _)
  have bo : B ⊆ z.F := b.trans sdiff_subset
  have off (q : Edge) (hq : q ∈ B) : x ∉ q :=
    fun e => (mem_sdiff.mp (b hq)).2 (mem_filter.mpr ⟨bo hq,e⟩)
  have dis : Disjoint A B := disjoint_left.mpr fun _ h k => (mem_sdiff.mp (b k)).2 (a h)
  have joint : Linear78 (A ∪ B) := by
    intro p hp q hq ne
    rcases mem_union.mp hp with i|i <;> rcases mem_union.mp hq with j|j
    · exact l p i q j ne
    · exact z.transversal a l size q (bo j) (off q j) p i
    · rw [inter_comm]; exact z.transversal a l size p (bo i) (off p i) q j
    · exact h p i q j ne
  have bound := z.no_nine (union_subset ao bo) joint
  rw [card_union_of_disjoint dis] at bound
  rw [card_sdiff_of_subset (show star z.F x ⊆ z.F from filter_subset _ _)]
  unfold deg at t
  omega

end Stars15.Frame78
