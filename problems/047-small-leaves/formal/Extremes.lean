import Spectrum
import PackingSharp

/-!
Both sharp statements. The obstruction as a face table is unconditional.
The size of the largest stuck packing is relative to a given system on
a label type with at least t+2 distinct points.
-/
namespace SparsePacking

universe u
variable {α : Type u} [DecidableEq α]

/-- A simple divisible table at the first exceptional mass, with no one
    legal block. The signed representation is exposed in the conclusion. -/
theorem simple_boundary {t : Nat} (ht : 2 ≤ t) {X : List α} {f : α → α}
    (nd : X.Nodup) (size : X.length = t + 1)
    (outside : ∀ x ∈ X, f x ∉ X)
    (inj : ∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y) :
    let L := X.map (fun x => f x :: X.erase x)
    ∃ E : Rows α, Profile t t E ∧
      (∀ T : List α, T.Nodup → T.length = t → degree E T ≤ 1) ∧
      (∀ T : List α, T.Nodup → T.length = t →
        degree E T + (if T ⊆ X then 1 else 0) = packingLoad L T) ∧
      (¬ ∃ B, Column t E B) ∧ (¬ ∃ P, Realizes t t E P) := by
  let L := X.map (fun x => f x :: X.erase x)
  obtain ⟨valid, core, cap, no⟩ := sharp_boundary ht nd size outside inj
  have ls : L.length = t+1 := (List.length_map _).trans size
  have cover : ∀ x ∈ X, 0 < packingLoad L (X.erase x) := by
    intro x hx
    rw [core x hx]
    decide
  obtain ⟨E, prof, balance⟩ := exchange_table nd size ls valid cover
  refine ⟨E, prof, ?_, balance, no E balance, ?_⟩
  · intro T nt st
    exact Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_of_eq (balance T nt st)) (cap T nt st))
  · rintro ⟨P, length, blocks, same⟩
    obtain ⟨B, hb⟩ := List.exists_mem_of_ne_nil P (by intro e; rw [e, List.length_nil] at length; omega)
    obtain ⟨n, l⟩ := blocks B hb
    apply no E balance
    refine ⟨B, n, l, ?_⟩
    intro b h
    rw [same _ (n.erase b) (by rw [List.length_erase_of_mem h, l, Nat.add_sub_cancel])]
    exact owned hb List.erase_subset

theorem first_failure {t : Nat} (ht : 2 ≤ t) :
    ∃ E : Rows Nat, Profile t t E ∧
      (∀ T : List Nat, T.Nodup → T.length = t → degree E T ≤ 1) ∧
      (¬ ∃ B, Column t E B) ∧ (¬ ∃ P, Realizes t t E P) := by
  let X := List.range (t+1)
  let f := fun x : Nat => x + (t+1)
  have fresh : ∀ x ∈ X, f x ∉ X := by
    intro x _ h
    have bound := List.mem_range.mp h
    unfold f at bound
    omega
  obtain ⟨E, p, cap, _, no, none⟩ := simple_boundary ht (X := X) (f := f)
    List.nodup_range List.length_range fresh (fun _ _ _ _ e => Nat.add_right_cancel e)
  exact ⟨E, p, cap, no, none⟩

theorem nonblock {t : Nat} {L : List (List α)} (sys : IsSystem t L)
    {W : List α} (nw : W.Nodup) (lw : t + 2 ≤ W.length) :
    ∃ X : List α, X.Nodup ∧ X.length = t+1 ∧ (∀ A ∈ L, ¬ X ⊆ A) := by
  let T := W.take t
  have nt : T.Nodup := (List.take_sublist t W).nodup nw
  have st : T.length = t := List.length_take.trans (Nat.min_eq_left (by omega))
  have used := sys.unit T nt st
  obtain ⟨A, ha, sub⟩ := has_owner (T := T) (L := L) (by rw [used]; decide)
  have outside : ¬ W ⊆ A := by
    intro inc
    have bound := nw.length_le_of_subset inc
    rw [(sys.blocks A ha).2] at bound
    omega
  obtain ⟨z, _, az⟩ := outside_of_not_subset outside
  refine ⟨z :: T, List.nodup_cons.mpr ⟨fun h => az (sub h), nt⟩, by rw [List.length_cons, st], ?_⟩
  have perm := List.perm_cons_erase ha
  rw [same_load perm, packingLoad_cons, ite_eq_left sub] at used
  intro B hb inside
  obtain ⟨zb, inB⟩ := List.cons_subset.mp inside
  rcases List.mem_cons.mp (perm.subset hb) with rfl | hb
  · exact az zb
  · have pos := owned hb inB
    omega

/-- Among inclusion-maximal incomplete packings the largest is exactly
    t blocks short. This includes every actual system on more than t+1
    labels. Both existence and the universal upper bound are explicit. -/
theorem largest_stuck {t : Nat} (ht : 2 ≤ t) {L : List (List α)} (sys : IsSystem t L)
    {W : List α} (nw : W.Nodup) (lw : t + 2 ≤ W.length) :
    (∃ P : List (List α), Stuck t P ∧ P.length + t = L.length) ∧
    ∀ Q : List (List α), Stuck t Q → Q.length + t ≤ L.length := by
  obtain ⟨X, nd, len, absent⟩ := nonblock sys nw lw
  obtain ⟨P, stuck, gap, _⟩ := exchange_nonblock ht sys nd len absent
  exact ⟨⟨P, stuck, gap⟩, fun _ h => shortfall (by omega) sys h⟩

end SparsePacking
