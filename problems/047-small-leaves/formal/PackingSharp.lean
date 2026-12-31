import PackingDesign

/-!
Replace each point of a core by its own fresh label, once. The resulting
blocks pack all t-faces and cover each core face exactly once. After the
core is deducted, no supported column remains when the strength is at
least two. The fresh labels need only be distinct on the core.
-/

namespace SparsePacking

universe u
variable {α : Type u} [DecidableEq α]

/-- Count a face by its possible indices in a list of blocks. -/
private theorem indexed_load (g : α → List α) (T A : List α) (nd : A.Nodup)
    (unique : ∀ x ∈ A, ∀ y ∈ A, T ⊆ g x → T ⊆ g y → x = y) :
    packingLoad (A.map g) T ≤ 1 ∧
      (0 < packingLoad (A.map g) T ↔ ∃ x ∈ A, T ⊆ g x) := by
  induction A with
  | nil =>
    refine ⟨Nat.zero_le 1, ?_, ?_⟩
    · exact fun h => False.elim (Nat.lt_irrefl 0 h)
    · rintro ⟨x, hx, _⟩
      cases hx
  | cons x A ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨cap, hit⟩ := ih tail (fun a ha b hb =>
      unique a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
    rw [List.map_cons, packingLoad_cons]
    by_cases here : T ⊆ g x
    · have zero : packingLoad (A.map g) T = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        obtain ⟨y, hy, sub⟩ := hit.mp pos
        have eq := unique x List.mem_cons_self y (List.mem_cons_of_mem x hy) here sub
        exact fresh (eq.symm ▸ hy)
      rw [ite_eq_left here, zero, Nat.add_zero]
      exact ⟨Nat.le_refl _, fun _ => ⟨x, List.mem_cons_self, here⟩, fun _ => Nat.succ_pos 0⟩
    · rw [ite_eq_right here, Nat.zero_add]
      refine ⟨cap, ?_, ?_⟩
      · intro pos
        obtain ⟨y, hy, sub⟩ := hit.mp pos
        exact ⟨y, List.mem_cons_of_mem x hy, sub⟩
      · rintro ⟨y, hy, sub⟩
        have old : y ∈ A := (List.mem_cons.mp hy).resolve_left (fun eq => here (eq ▸ sub))
        exact hit.mpr ⟨y, old, sub⟩

/-- Two different blocks cannot share a t-face. A shared face would fit
inside the core with both indexing labels removed. -/
private theorem unique_owner {X T : List α} {f : α → α}
    (nd : X.Nodup) (nt : T.Nodup) (size : X.length = T.length + 1)
    (outside : ∀ x ∈ X, f x ∉ X)
    (inj : ∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y) :
    ∀ x ∈ X, ∀ y ∈ X, T ⊆ f x :: X.erase x → T ⊆ f y :: X.erase y → x = y := by
  intro x hx y hy fromX fromY
  apply Decidable.byContradiction
  intro ne
  have miss : x ∉ T := by
    intro used
    rcases List.mem_cons.mp (fromX used) with eq | h
    · apply outside x hx
      rw [← eq]
      exact hx
    · exact nd.not_mem_erase h
  have separated : f y ∉ f x :: X.erase x := by
    intro h
    rcases List.mem_cons.mp h with eq | h
    · exact ne (inj x hx y hy eq.symm)
    · exact outside y hy (List.mem_of_mem_erase h)
  have sub : T ⊆ X.erase y := by
    intro z hz
    exact (List.mem_cons.mp (fromY hz)).resolve_left (fun eq => separated (eq ▸ fromX hz))
  have full : x :: T ⊆ X.erase y :=
    List.cons_subset.mpr ⟨nd.mem_erase_iff.mpr ⟨ne, hx⟩, sub⟩
  have larger := List.nodup_cons.mpr (And.intro miss nt)
  have bound := larger.length_le_of_subset full
  rw [List.length_cons, List.length_erase_of_mem hy, size, Nat.add_sub_cancel] at bound
  omega

/-- Two different exterior labels must occur. Deleting a third point
would leave both in a face required to have only one. -/
private theorem impossible_deletions {B X : List α} (nd : B.Nodup) (size : 3 ≤ B.length)
    (each : ∀ a ∈ B, ∃ u ∈ B.erase a, u ∉ X ∧
      ∀ v ∈ B.erase a, v ∉ X → v = u) : False := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (l := B) (by omega)
  obtain ⟨u, hu, ou, _⟩ := each a ha
  have ub : u ∈ B := List.mem_of_mem_erase hu
  obtain ⟨v, hv, ov, _⟩ := each u ub
  obtain ⟨vu, vb⟩ := nd.mem_erase_iff.mp hv
  have remains : 0 < ((B.erase u).erase v).length := by
    rw [List.length_erase_of_mem hv, List.length_erase_of_mem ub]
    omega
  obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos remains
  obtain ⟨zv, hz'⟩ := (nd.erase u).mem_erase_iff.mp hz
  obtain ⟨zu, zb⟩ := nd.mem_erase_iff.mp hz'
  obtain ⟨w, _, _, onlyOne⟩ := each z zb
  have pu : u = w := onlyOne u (nd.mem_erase_iff.mpr ⟨zu.symm, ub⟩) ou
  have pv : v = w := onlyOne v (nd.mem_erase_iff.mpr ⟨zv.symm, vb⟩) ov
  exact vu (pv.trans pu.symm)

/-- The replacement list is valid, has unit load on each deletion of X
and load at most one everywhere at strength t. The last assertion uses
only the residual identity at that strength, including on zero faces. -/
theorem sharp_boundary {t : Nat} {X : List α} {f : α → α}
    (ht : 2 ≤ t) (nd : X.Nodup) (size : X.length = t + 1)
    (outside : ∀ x ∈ X, f x ∉ X)
    (inj : ∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y) :
    let L := X.map (fun x => f x :: X.erase x)
    (∀ B ∈ L, B.Nodup ∧ B.length = t + 1) ∧
    (∀ x ∈ X, packingLoad L (X.erase x) = 1) ∧
    (∀ T : List α, T.Nodup → T.length = t → packingLoad L T ≤ 1) ∧
    (∀ E : Rows α, (∀ T : List α, T.Nodup → T.length = t →
      degree E T + (if T ⊆ X then 1 else 0) = packingLoad L T) →
      ¬ ∃ B, Column t E B) := by
  let g := fun x => f x :: X.erase x
  have load (T : List α) (nt : T.Nodup) (len : T.length = t) :
      packingLoad (X.map g) T ≤ 1 ∧
      (0 < packingLoad (X.map g) T ↔ ∃ x ∈ X, T ⊆ g x) :=
    indexed_load g T X nd (unique_owner nd nt (by rw [len, size]) outside inj)
  refine ⟨?_, ?_, fun T nt len => (load T nt len).1, ?_⟩
  · intro B hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    refine ⟨List.nodup_cons.mpr ⟨?_, nd.erase x⟩, ?_⟩
    · exact fun h => outside x hx (List.mem_of_mem_erase h)
    · rw [List.length_cons, List.length_erase_of_mem hx, size, Nat.add_sub_cancel]
  · intro x hx
    have len : (X.erase x).length = t := by
      rw [List.length_erase_of_mem hx, size, Nat.add_sub_cancel]
    obtain ⟨cap, hit⟩ := load (X.erase x) (nd.erase x) len
    exact Nat.le_antisymm cap (hit.mpr ⟨x, hx, List.subset_cons_self (f x) (X.erase x)⟩)
  · rintro E balance ⟨B, nb, len, rim⟩
    apply impossible_deletions (X := X) nb (by omega)
    intro a ha
    have sz : (B.erase a).length = t := by
      rw [List.length_erase_of_mem ha, len, Nat.add_sub_cancel]
    have pos := rim a ha
    have eq := balance (B.erase a) (nb.erase a) sz
    obtain ⟨cap, hit⟩ := load (B.erase a) (nb.erase a) sz
    have notCore : ¬ B.erase a ⊆ X := by
      intro inside
      rw [ite_eq_left inside] at eq
      exact Nat.not_le_of_gt (Nat.succ_lt_succ pos) (Nat.le_trans (Nat.le_of_eq eq) cap)
    rw [ite_eq_right notCore, Nat.add_zero] at eq
    rw [eq] at pos
    obtain ⟨x, hx, sub⟩ := hit.mp pos
    change B.erase a ⊆ f x :: X.erase x at sub
    refine ⟨f x, ?_, outside x hx, ?_⟩
    · apply Decidable.byContradiction
      intro absent
      apply notCore
      intro y hy
      exact List.mem_of_mem_erase ((List.mem_cons.mp (sub hy)).resolve_left
        (fun e => absent (e ▸ hy)))
    · intro v hv ov
      exact (List.mem_cons.mp (sub hv)).resolve_right (fun h => ov (List.mem_of_mem_erase h))

end SparsePacking
