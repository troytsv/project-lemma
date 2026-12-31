import PackingDesign

/-!
From a family of blocks to its full table of faces. The argument applies
to lists, including blocks repeated with arbitrary multiplicity.
-/
namespace SparsePacking

universe u
variable {α : Type u} [DecidableEq α]

theorem degree_append (D E : Rows α) (I : List α) :
    degree (D ++ E) I = degree D I + degree E I := by
  induction D with
  | nil => exact (Nat.zero_add _).symm
  | cons r D ih => rw [List.cons_append, degree, degree, ih, Nat.add_assoc]

private def deck (B : List α) : Rows α := B.map (fun x => (B.erase x, 1))

private theorem sum_units (B : List α) (f : α → List α) :
    degree (B.map fun x => (f x, 1)) [] = B.length := by
  induction B with
  | nil => rfl
  | cons x B ih =>
    rw [List.map_cons, degree, ite_eq_left (List.nil_subset _), ih, List.length_cons, Nat.add_comm]

theorem degree_positive_of_member {T : List α} {E : Rows α}
    (mem : (T, 1) ∈ E) : 0 < degree E T := by
  induction E with
  | nil => contradiction
  | cons r E ih =>
    rcases List.mem_cons.mp mem with h | h
    · subst r
      rw [degree, ite_eq_left (List.Subset.refl _)]
      omega
    · rw [degree]
      exact Nat.lt_of_lt_of_le (ih h) (Nat.le_add_left _ _)

/-- Build one column. Removing it exhausts the table, so the deletion
    identity also evaluates every lower-dimensional degree. -/
private theorem single_deck {t : Nat} {B : List α}
    (nd : B.Nodup) (len : B.length = t+1) :
    Uniform t (deck B) ∧ ∀ I : List α, I.Nodup → I.length ≤ t →
      degree (deck B) I = (if I ⊆ B then t+1-I.length else 0) := by
  have u : Uniform t (deck B) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact ⟨nd.erase x, by rw [List.length_erase_of_mem hx, len, Nat.add_sub_cancel]⟩
  have c : Column t (deck B) B :=
    ⟨nd, len, fun x hx => degree_positive_of_member (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩
  obtain ⟨F, _, cut⟩ := take_column u c
  have empty := cut [] List.nodup_nil (Nat.zero_le _)
  rw [deck, sum_units, len, ite_eq_left (List.nil_subset _), List.length_nil, Nat.sub_zero] at empty
  refine ⟨u, ?_⟩
  intro I ni le
  have mono := degree_mono F (List.nil_subset I)
  rw [cut I ni le]
  omega

theorem table_of_blocks {t : Nat} (L : List (List α))
    (valid : ∀ B ∈ L, B.Nodup ∧ B.length = t+1) :
    ∃ D : Rows α, Profile t L.length D ∧
      ∀ T : List α, T.Nodup → T.length = t → degree D T = packingLoad L T := by
  induction L with
  | nil =>
    refine ⟨[], ⟨?_, ?_, ?_⟩, ?_⟩
    · intro _ h; contradiction
    · exact fun _ _ _ => Nat.dvd_zero _
    · rw [List.length_nil, Nat.mul_zero]; rfl
    · exact fun _ _ _ => rfl
  | cons B L ih =>
    obtain ⟨nd, len⟩ := valid B List.mem_cons_self
    obtain ⟨D, p, fits⟩ := ih (fun A h => valid A (List.mem_cons_of_mem _ h))
    obtain ⟨u, left⟩ := single_deck nd len
    refine ⟨deck B ++ D, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro r hr
      exact (List.mem_append.mp hr).elim (u r) (p.uniform r)
    · intro I ni le
      rw [degree_append, left I ni le]
      refine Nat.dvd_add ?_ (p.divisible I ni le)
      split
      · exact Nat.dvd_refl _
      · exact Nat.dvd_zero _
    · rw [degree_append, deck, sum_units, len, p.mass, List.length_cons, Nat.mul_succ, Nat.add_comm]
    · intro T nt sz
      rw [degree_append, left T nt (Nat.le_of_eq sz), fits T nt sz, packingLoad_cons,
        sz, show t+1-t = 1 from by omega]

/-- Remove the faces of X exactly once. No particular distribution of
    the face loads among the original blocks is required. -/
theorem exchange_table {t : Nat} {X : List α} {L : List (List α)}
    (nd : X.Nodup) (len : X.length = t+1) (size : L.length = t+1)
    (valid : ∀ B ∈ L, B.Nodup ∧ B.length = t+1)
    (cover : ∀ x ∈ X, 0 < packingLoad L (X.erase x)) :
    ∃ E : Rows α, Profile t t E ∧ ∀ T : List α, T.Nodup → T.length = t →
      degree E T + (if T ⊆ X then 1 else 0) = packingLoad L T := by
  obtain ⟨D, p, loads⟩ := table_of_blocks L valid
  have rim : Rim D X := by
    intro x hx
    have sz : (X.erase x).length = t := by
      rw [List.length_erase_of_mem hx, len, Nat.add_sub_cancel]
    rw [loads _ (nd.erase x) sz]
    exact cover x hx
  obtain ⟨E, u, cut⟩ := take_column p.uniform ⟨nd, len, rim⟩
  refine ⟨E, ⟨u, ?_, ?_⟩, ?_⟩
  · intro I ni le
    have dv := p.divisible I ni le
    rw [cut I ni le, Nat.add_comm (degree E I)] at dv
    refine (Nat.dvd_add_iff_right ?_).mpr dv
    split
    · exact Nat.dvd_refl _
    · exact Nat.dvd_zero _
  · have e := p.mass
    rw [cut [] List.nodup_nil (Nat.zero_le _), ite_eq_left (List.nil_subset _),
      List.length_nil, Nat.sub_zero, size, Nat.mul_succ] at e
    exact Nat.add_right_cancel e
  · intro T nt sz
    rw [← loads T nt sz, cut T nt (Nat.le_of_eq sz), sz, show t+1-t = 1 from by omega]

end SparsePacking
