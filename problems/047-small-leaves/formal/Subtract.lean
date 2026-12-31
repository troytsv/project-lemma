import OneColumn

/-!
Taking an entire column from a nonnegative face array. The update is
local even for a list with repeated records and zero coefficients.
-/
namespace SparsePacking

universe u
variable {α : Type u} [DecidableEq α]

/-- Remove exactly one copy of a positive face. All smaller degrees
change by its incidence indicator, irrespective of the row order. -/
private theorem take_face {t : Nat} {E : Rows α} {T : List α}
    (u : Uniform t E) (nd : T.Nodup) (sz : T.length = t) (pos : 0 < degree E T) :
    ∃ F : Rows α, Uniform t F ∧ ∀ I : List α,
      degree E I = degree F I + (if I ⊆ T then 1 else 0) := by
  induction E with
  | nil => exact False.elim (Nat.lt_irrefl _ pos)
  | cons r E ih =>
    obtain ⟨R, w⟩ := r
    have hR : R.Nodup ∧ R.length = t := u (R, w) List.mem_cons_self
    have tail : Uniform t E := fun p hp => u p (List.mem_cons_of_mem _ hp)
    by_cases hit : T ⊆ R ∧ 0 < w
    · have rev : R ⊆ T := by
        intro a ha
        by_cases inside : a ∈ T
        · exact inside
        · have nd' := List.nodup_cons.mpr (And.intro inside nd)
          have bound := nd'.length_le_of_subset (List.cons_subset.mpr ⟨ha, hit.1⟩)
          rw [List.length_cons, sz, hR.2] at bound
          omega
      refine ⟨(R, w-1) :: E, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hR
        · exact tail p hp
      · intro I
        simp only [degree]
        by_cases sub : I ⊆ T
        · rw [ite_eq_left sub, ite_eq_left (List.Subset.trans sub hit.1),
            ite_eq_left (List.Subset.trans sub hit.1)]
          omega
        · have out : ¬ I ⊆ R := fun h => sub (List.Subset.trans h rev)
          simp only [ite_eq_right out, ite_eq_right sub, Nat.add_zero]
    · have next : 0 < degree E T := by
        rw [degree] at pos
        by_cases sub : T ⊆ R
        · have zero := Nat.eq_zero_of_not_pos (fun h => hit ⟨sub,h⟩)
          rw [ite_eq_left sub, zero, Nat.zero_add] at pos
          exact pos
        · rw [ite_eq_right sub, Nat.zero_add] at pos
          exact pos
      obtain ⟨F, hF, cut⟩ := ih tail next
      refine ⟨(R, w) :: F, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hR
        · exact hF p hp
      · intro I
        rw [degree, degree, cut I, Nat.add_assoc]

private theorem under_erase {I B : List α} {x : α} (nd : B.Nodup) :
    I ⊆ B.erase x ↔ I ⊆ B ∧ x ∉ I := by
  constructor
  · intro h
    exact ⟨List.Subset.trans h List.erase_subset, fun hx => nd.not_mem_erase (h hx)⟩
  · intro h y hy
    exact nd.mem_erase_iff.mpr ⟨fun e => h.2 (e ▸ hy), h.1 hy⟩

/-- Take the faces opposite the labels currently in X. Every other
requested face survives because it contains the label just erased. -/
private theorem take_part {t : Nat} {E : Rows α} {B : List α}
    (u : Uniform t E) (nd : B.Nodup) (sz : B.length = t+1)
    (X : List α) (nx : X.Nodup) (sub : X ⊆ B)
    (needed : ∀ x ∈ X, 0 < degree E (B.erase x)) :
    ∃ F : Rows α, Uniform t F ∧ ∀ I : List α,
      degree E I = degree F I +
        (if I ⊆ B then X.countP (fun x => decide (x ∉ I)) else 0) := by
  induction X generalizing E with
  | nil => exact ⟨E, u, by intro I; simp⟩
  | cons x X ih =>
    obtain ⟨fresh, nx⟩ := List.nodup_cons.mp nx
    obtain ⟨hx, subX⟩ := List.cons_subset.mp sub
    have len : (B.erase x).length = t := by
      rw [List.length_erase_of_mem hx, sz, Nat.add_sub_cancel]
    obtain ⟨G, ug, cut⟩ := take_face u (nd.erase x) len (needed x List.mem_cons_self)
    have next : ∀ y ∈ X, 0 < degree G (B.erase y) := by
      intro y hy
      have ne : x ≠ y := fun h => fresh (h.symm ▸ hy)
      have deny : ¬ B.erase y ⊆ B.erase x := fun h =>
        nd.not_mem_erase (h (nd.mem_erase_iff.mpr ⟨ne,hx⟩))
      have p := needed y (List.mem_cons_of_mem _ hy)
      rwa [cut, ite_eq_right deny, Nat.add_zero] at p
    obtain ⟨F, uf, cuts⟩ := ih ug nx subX next
    refine ⟨F, uf, ?_⟩
    intro I
    rw [cut, cuts, List.countP_cons, Nat.add_assoc]
    by_cases h : I ⊆ B
    · simp [under_erase nd, h]
    · simp [under_erase nd, h]

private theorem missing_count {I B : List α}
    (nd : B.Nodup) (ni : I.Nodup) (sub : I ⊆ B) :
    B.countP (fun x => decide (x ∉ I)) = B.length - I.length := by
  let keep := fun x => decide (x ∈ I)
  have incl : I ⊆ B.filter keep := by
    intro a ha
    exact List.mem_filter.mpr ⟨sub ha, by simp [keep, ha]⟩
  have incl' : B.filter keep ⊆ I := by
    intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  have nd' : (B.filter keep).Nodup := List.filter_sublist.nodup nd
  have eq := Nat.le_antisymm (nd'.length_le_of_subset incl') (ni.length_le_of_subset incl)
  have split (Y : List α) :
      Y.countP (fun x => decide (x ∉ I)) + Y.countP keep = Y.length := by
    induction Y with
    | nil => rfl
    | cons x Y ih =>
      rw [List.countP_cons, List.countP_cons, List.length_cons]
      unfold keep at ih ⊢
      by_cases h : x ∈ I
      · simp [h] at ih ⊢
        omega
      · simp [h] at ih ⊢
        omega
  have total := split B
  rw [List.countP_eq_length_filter (p := keep), eq] at total
  omega

theorem take_column {t : Nat} {E : Rows α} {B : List α} (u : Uniform t E) (c : Column t E B) :
    ∃ F : Rows α, Uniform t F ∧ ∀ I : List α, I.Nodup → I.length ≤ t →
      degree E I = degree F I + (if I ⊆ B then t + 1 - I.length else 0) := by
  obtain ⟨nd, len, rim⟩ := c
  obtain ⟨F, uf, cut⟩ := take_part u nd len B nd (List.Subset.refl _) rim
  refine ⟨F, uf, ?_⟩
  intro I ni _
  rw [cut]
  by_cases sub : I ⊆ B
  · rw [missing_count nd ni sub, len]
  · simp only [ite_eq_right sub]

theorem decompose {t m : Nat} {E : Rows α} (p : Profile t m E) (small : m < t) :
    ∃ L, Realizes t m E L := by
  induction m generalizing E with
  | zero =>
    refine ⟨[], rfl, by simp, ?_⟩
    intro T _ _
    have empty := degree_mono E (List.nil_subset T)
    rw [p.mass, Nat.mul_zero] at empty
    exact Nat.eq_zero_of_le_zero empty
  | succ m ih =>
    obtain ⟨B, c⟩ := one_column p (Nat.succ_pos _) small
    obtain ⟨F, uniform, cut⟩ := take_column p.uniform c
    have div : Divisible t F := by
      intro I ni le
      have d := p.divisible I ni le
      rw [cut I ni le, Nat.add_comm (degree F I)] at d
      have piece : t+1-I.length ∣ (if I ⊆ B then t+1-I.length else 0) := by
        split
        · exact Nat.dvd_refl _
        · exact Nat.dvd_zero _
      exact (Nat.dvd_add_iff_right piece).mpr d
    have mass : degree F [] = (t+1)*m := by
      have before := p.mass
      rw [cut [] List.nodup_nil (Nat.zero_le _), ite_eq_left (List.nil_subset B),
        List.length_nil, Nat.sub_zero, Nat.mul_succ] at before
      exact Nat.add_right_cancel before
    obtain ⟨L, size, valid, same⟩ :=
      ih (E := F) ⟨uniform, div, mass⟩ (by omega)
    refine ⟨B :: L, ?_, ?_, ?_⟩
    · rw [List.length_cons, size]
    · intro A ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨c.1,c.2.1⟩
      · exact valid A ha
    · intro T nt lt
      rw [cut T nt (Nat.le_of_eq lt), List.map_cons, degree,
        same T nt lt, lt, Nat.add_comm]
      have : t + 1 - t = 1 := by omega
      rw [this]

end SparsePacking
