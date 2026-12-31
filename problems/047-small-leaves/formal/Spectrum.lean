import Owners

/-!
The first gap in the sizes of inclusion-maximal packings, relative to an
actual index-one system. A system and a packing use the same label type.
-/
namespace SparsePacking

universe u
variable {α : Type u} [DecidableEq α]

structure IsSystem (t : Nat) (L : List (List α)) : Prop where
  blocks : ∀ B ∈ L, B.Nodup ∧ B.length = t+1
  unit : ∀ T : List α, T.Nodup → T.length = t → packingLoad L T = 1

structure Stuck (t : Nat) (P : List (List α)) : Prop where
  blocks : ∀ B ∈ P, B.Nodup ∧ B.length = t+1
  packing : ∀ T : List α, T.Nodup → T.length = t → packingLoad P T ≤ 1
  incomplete : ∃ T : List α, T.Nodup ∧ T.length = t ∧ packingLoad P T = 0
  maximal : ∀ B : List α, B.Nodup → B.length = t+1 →
    ∃ b ∈ B, packingLoad P (B.erase b) = 1

theorem shortfall {t : Nat} (ht : 0 < t) {L P : List (List α)} (sys : IsSystem t L)
    (stuck : Stuck t P) : P.length + t ≤ L.length := by
  by_cases longer : L.length ≤ P.length
  · let R := P.take L.length
    have mono (T : List α) : packingLoad R T ≤ packingLoad P T := by
      have eq := packingLoad_append R (P.drop L.length) T
      unfold R at eq
      rw [List.take_append_drop] at eq
      have lower := Nat.le_add_right (packingLoad (P.take L.length) T) (packingLoad (P.drop L.length) T)
      exact Nat.le_trans lower (Nat.le_of_eq eq.symm)
    obtain ⟨D, p, fits⟩ := table_of_blocks L sys.blocks
    have mass : degree D [] = (t+1) * (R.length + 0) := by
      have e : R.length + 0 = L.length :=
        (Nat.add_zero R.length).trans (List.length_take.trans (Nat.min_eq_left longer))
      exact p.mass.trans (congrArg (fun x => (t+1) * x) e.symm)
    have valid : ∀ B ∈ R, B.Nodup ∧ B.length = t+1 :=
      fun B h => stuck.blocks B (List.mem_of_mem_take h)
    have full : ∀ T : List α, T.Nodup → T.length = t → degree D T = 1 :=
      fun T n s => (fits T n s).trans (sys.unit T n s)
    have cap : ∀ T : List α, T.Nodup → T.length = t → packingLoad R T ≤ 1 :=
      fun T n s => Nat.le_trans (mono T) (stuck.packing T n s)
    obtain ⟨T, nt, st, zero⟩ := stuck.incomplete
    obtain ⟨extra, size, _, _, done'⟩ :=
      complete_packing p.uniform p.divisible full mass valid cap ht
    have val := done' T nt st
    rw [List.eq_nil_of_length_eq_zero size, List.append_nil] at val
    have cm := mono T
    omega
  · by_cases gap : P.length + t ≤ L.length
    · exact gap
    let m := L.length - P.length
    obtain ⟨D, p, fits⟩ := table_of_blocks L sys.blocks
    have mass : degree D [] = (t+1)*(P.length + m) := by
      rw [p.mass, show P.length + m = L.length by unfold m; omega]
    have full : ∀ T : List α, T.Nodup → T.length = t → degree D T = 1 :=
      fun T n s => (fits T n s).trans (sys.unit T n s)
    obtain ⟨extra, size, _, blocks, result⟩ :=
      complete_packing p.uniform p.divisible full mass stuck.blocks stuck.packing
        (show m < t by unfold m; omega)
    have ne : extra ≠ [] := by
      intro h
      rw [h, List.length_nil] at size
      unfold m at size
      omega
    obtain ⟨B, mem⟩ := List.exists_mem_of_ne_nil extra ne
    obtain ⟨nb, lb⟩ := blocks B (List.mem_append.mpr (Or.inr mem))
    obtain ⟨b, hb, used⟩ := stuck.maximal B nb lb
    have eq := result _ (nb.erase b) (by rw [List.length_erase_of_mem hb, lb, Nat.add_sub_cancel])
    rw [packingLoad_append, used] at eq
    have pos := owned mem (show B.erase b ⊆ B from List.erase_subset)
    omega

theorem positive_row {t : Nat} {E : Rows α} (u : Uniform t E)
    (pos : 0 < degree E []) :
    ∃ T : List α, T.Nodup ∧ T.length = t ∧ 0 < degree E T := by
  induction E with
  | nil => exact False.elim (Nat.lt_irrefl _ pos)
  | cons r E ih =>
    obtain ⟨T, w⟩ := r
    obtain ⟨n, len⟩ := u _ List.mem_cons_self
    by_cases hp : 0 < w
    · refine ⟨T, n, len, ?_⟩
      rw [degree, ite_eq_left (List.Subset.refl T)]
      omega
    rw [degree, ite_eq_left (List.nil_subset T)] at pos
    obtain ⟨U, nu, lu, hit⟩ := ih (fun r h => u r (List.mem_cons_of_mem _ h)) (by omega)
    refine ⟨U, nu, lu, ?_⟩
    rw [degree]
    omega

/-- Exchanging the neighborhood of any nonblock gives a stuck packing. -/
theorem exchange_nonblock {t : Nat} (ht : 2 ≤ t) {L : List (List α)} (sys : IsSystem t L)
    {X : List α} (nd : X.Nodup) (len : X.length = t+1) (absent : ∀ A ∈ L, ¬ X ⊆ A) :
    ∃ P : List (List α), Stuck t P ∧ P.length + t = L.length ∧ X ∈ P := by
  have hit : ∀ y ∈ X, 0 < packingLoad L (X.erase y) := by
    intro y hy
    rw [sys.unit _ (nd.erase y) (by rw [List.length_erase_of_mem hy, len, Nat.add_sub_cancel])]
    decide
  obtain ⟨M, R, perm, lm, near, covered⟩ :=
    select_owners nd X nd (List.Subset.refl _) L absent hit
  have valid : ∀ A ∈ M, A.Nodup ∧ A.length = t+1 :=
    fun A h => sys.blocks A (perm.symm.subset (List.mem_append.mpr (Or.inl h)))
  have all (T : List α) (nt : T.Nodup) (st : T.length = t) :
      packingLoad M T + packingLoad R T = 1 := by
    rw [← packingLoad_append, ← same_load perm, sys.unit T nt st]
  obtain ⟨E, p, deleted⟩ := exchange_table nd len (lm.trans len) valid covered
  have split (T : List α) (nt : T.Nodup) (st : T.length = t) :
      degree E T + packingLoad (X :: R) T = 1 := by
    rw [packingLoad_cons, ← Nat.add_assoc, deleted T nt st, all T nt st]
  refine ⟨X :: R, ⟨?_, ?_, ?_, ?_⟩, ?_, List.mem_cons_self⟩
  · intro B h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨nd, len⟩
    · exact sys.blocks B (perm.symm.subset (List.mem_append.mpr (Or.inr h)))
  · intro T nt st
    have w := split T nt st
    omega
  · have pos : 0 < degree E [] := by
      rw [p.mass]
      exact Nat.mul_pos (by omega) (by omega)
    obtain ⟨T, nt, st, e⟩ := positive_row p.uniform pos
    have w := split T nt st
    exact ⟨T, nt, st, by omega⟩
  · intro B nb lb
    obtain ⟨b, hb, reason⟩ := unserved_face ht nd len nb lb valid near
    have st : (B.erase b).length = t := by rw [List.length_erase_of_mem hb, lb, Nat.add_sub_cancel]
    have both := all _ (nb.erase b) st
    have left := deleted _ (nb.erase b) st
    refine ⟨b, hb, ?_⟩
    rw [packingLoad_cons]
    rcases reason with yes | none
    · rw [ite_eq_left yes] at left ⊢
      omega
    · omega
  · have n := perm.length_eq
    rw [List.length_append] at n
    rw [List.length_cons]
    omega

end SparsePacking
