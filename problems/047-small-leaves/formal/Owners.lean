import FaceTable

/-!
Exchange at a nonblock. An owner of a face is a block containing it.
All loads count occurrences, even if different lists name the same set.
-/
namespace SparsePacking

universe u
variable {α : Type u} [DecidableEq α]

theorem same_load {L R : List (List α)} (perm : L.Perm R) (T : List α) :
    packingLoad L T = packingLoad R T := by
  induction perm with
  | nil => rfl
  | cons a _ ih => rw [packingLoad_cons, packingLoad_cons, ih]
  | swap a b s => rw [packingLoad_cons, packingLoad_cons, packingLoad_cons,
      packingLoad_cons, Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem has_owner {L : List (List α)} {T : List α} (h : 0 < packingLoad L T) :
    ∃ A ∈ L, T ⊆ A := by
  induction L with
  | nil => exact False.elim (Nat.lt_irrefl _ h)
  | cons a L ih =>
    by_cases sub : T ⊆ a
    · exact ⟨a, List.mem_cons_self, sub⟩
    rw [packingLoad_cons, ite_eq_right sub, Nat.zero_add] at h
    obtain ⟨A, mem, incl⟩ := ih h
    exact ⟨A, List.mem_cons_of_mem _ mem, incl⟩

theorem owned {L : List (List α)} {T A : List α} (ha : A ∈ L) (sub : T ⊆ A) :
    0 < packingLoad L T := by
  rw [same_load (List.perm_cons_erase ha), packingLoad_cons, ite_eq_left sub]
  omega

/-- Select the owners one by one. A block containing two different
    deletions would contain the entire nonblock. -/
theorem select_owners {X : List α} (nd : X.Nodup)
    (Y : List α) (ny : Y.Nodup) (incl : Y ⊆ X) (L : List (List α))
    (absent : ∀ A ∈ L, ¬ X ⊆ A)
    (hit : ∀ y ∈ Y, 0 < packingLoad L (X.erase y)) :
    ∃ M R : List (List α), L.Perm (M ++ R) ∧ M.length = Y.length ∧
      (∀ A ∈ M, ∃ y ∈ Y, X.erase y ⊆ A) ∧
      (∀ y ∈ Y, 0 < packingLoad M (X.erase y)) := by
  induction Y generalizing L with
  | nil => exact ⟨[], L, List.Perm.refl L, rfl, by simp, by simp⟩
  | cons x Y ih =>
    obtain ⟨fresh, n⟩ := List.nodup_cons.mp ny
    obtain ⟨hx, sub⟩ := List.cons_subset.mp incl
    obtain ⟨A, ha, ax⟩ := has_owner (hit x List.mem_cons_self)
    have pa := List.perm_cons_erase ha
    have miss : x ∉ A := by
      intro present
      apply absent A ha
      intro z hz
      by_cases h : z = x
      · exact h.symm ▸ present
      exact ax (nd.mem_erase_iff.mpr ⟨h, hz⟩)
    have tail : ∀ y ∈ Y, 0 < packingLoad (L.erase A) (X.erase y) := by
      intro y hy
      have ne : x ≠ y := fun e => fresh (e.symm ▸ hy)
      have deny : ¬ X.erase y ⊆ A := fun h => miss (h (nd.mem_erase_iff.mpr ⟨ne,hx⟩))
      have v := hit y (List.mem_cons_of_mem _ hy)
      rwa [same_load pa, packingLoad_cons, ite_eq_right deny, Nat.zero_add] at v
    obtain ⟨M, R, p, cnt, covers, hits⟩ :=
      ih n sub (L.erase A) (fun B hb => absent B (List.mem_of_mem_erase hb)) tail
    refine ⟨A :: M, R, pa.trans (List.Perm.cons A p), by rw [List.length_cons, cnt, List.length_cons],
      ?_, ?_⟩
    · intro B hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨x, List.mem_cons_self, ax⟩
      obtain ⟨y, hy, by'⟩ := covers B hb
      exact ⟨y, List.mem_cons_of_mem _ hy, by'⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact owned List.mem_cons_self ax
      rw [packingLoad_cons]
      exact Nat.lt_of_lt_of_le (hits y hy) (Nat.le_add_left _ _)

theorem outside_of_not_subset {U V : List α} (h : ¬ U ⊆ V) :
    ∃ x ∈ U, x ∉ V := by
  apply Classical.byContradiction
  intro no
  apply h
  intro x hx
  by_cases v : x ∈ V
  · exact v
  exact False.elim (no ⟨x, hx, v⟩)

/-- Every proposed block has an internal face or a face with at least
    two exterior labels. This is where t ≥ 2 is needed. -/
theorem unserved_face {t : Nat} (ht : 2 ≤ t) {X B : List α}
    (nx : X.Nodup) (lx : X.length = t+1) (nb : B.Nodup) (lb : B.length = t+1)
    {M : List (List α)} (valid : ∀ A ∈ M, A.Nodup ∧ A.length = t+1)
    (covers : ∀ A ∈ M, ∃ x ∈ X, X.erase x ⊆ A) :
    ∃ b ∈ B, B.erase b ⊆ X ∨ packingLoad M (B.erase b) = 0 := by
  by_cases inner : ∃ b ∈ B, B.erase b ⊆ X
  · obtain ⟨b, hb, h⟩ := inner
    exact ⟨b, hb, Or.inl h⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil B (by intro e; rw [e, List.length_nil] at lb; omega)
  obtain ⟨y, hy, ny⟩ := outside_of_not_subset
    (show ¬ B.erase a ⊆ X from fun h => inner ⟨a, ha, h⟩)
  have yb := List.mem_of_mem_erase hy
  obtain ⟨z, hz, nz⟩ := outside_of_not_subset
    (show ¬ B.erase y ⊆ X from fun h => inner ⟨y, yb, h⟩)
  obtain ⟨zy, zb⟩ := nb.mem_erase_iff.mp hz
  have enough : ¬ B ⊆ [y,z] := by
    intro h
    have le := nb.length_le_of_subset h
    change B.length ≤ 2 at le
    omega
  obtain ⟨b, hb, bad⟩ := outside_of_not_subset enough
  have yb' : y ≠ b := by intro e; apply bad; simp [← e]
  have zb' : z ≠ b := by intro e; apply bad; simp [← e]
  refine ⟨b, hb, Or.inr ?_⟩
  apply Nat.eq_zero_of_not_pos
  intro hit
  obtain ⟨A, ha', contained⟩ := has_owner hit
  obtain ⟨x, hx, ax⟩ := covers A ha'
  have small : (z :: y :: X.erase x).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fun h => ny (List.mem_of_mem_erase h),
      nx.erase x⟩⟩
    intro h
    exact (List.mem_cons.mp h).elim zy (fun w => nz (List.mem_of_mem_erase w))
  have into : z :: y :: X.erase x ⊆ A :=
    List.cons_subset.mpr ⟨contained (nb.mem_erase_iff.mpr ⟨zb',zb⟩),
      List.cons_subset.mpr ⟨contained (nb.mem_erase_iff.mpr ⟨yb',yb⟩), ax⟩⟩
  have bound := small.length_le_of_subset into
  rw [List.length_cons, List.length_cons, List.length_erase_of_mem hx, (valid A ha').2, lx] at bound
  omega

end SparsePacking
