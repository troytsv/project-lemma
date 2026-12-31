import Subtract

/- Extend a prescribed prefix using incidence loads on the original labels.
   The leave is obtained internally, one old block at a time. -/
namespace SparsePacking

universe u
variable {α : Type u} [DecidableEq α]

def packingLoad (L : List (List α)) (T : List α) : Nat :=
  degree (L.map fun B => (B, 1)) T

theorem packingLoad_cons (B : List α) (L : List (List α)) (T : List α) :
    packingLoad (B :: L) T = (if T ⊆ B then 1 else 0) + packingLoad L T := rfl

theorem packingLoad_append (L R : List (List α)) (T : List α) :
    packingLoad (L ++ R) T = packingLoad L T + packingLoad R T := by
  induction L with
  | nil =>
    change packingLoad R T = 0 + packingLoad R T
    rw [Nat.zero_add]
  | cons B L ih =>
    rw [List.cons_append, packingLoad_cons, packingLoad_cons, ih, Nat.add_assoc]

/- The capacity inequality forces every erased face of the next block
   to be present, and becomes precisely the same inequality for the tail. -/
private theorem remove_prefix (t m : Nat) (old : List (List α)) (D : Rows α)
    (p : Profile t (old.length + m) D)
    (valid : ∀ B ∈ old, B.Nodup ∧ B.length = t+1)
    (fits : ∀ T : List α, T.Nodup → T.length = t → packingLoad old T ≤ degree D T) :
    ∃ E : Rows α, Profile t m E ∧ ∀ T : List α, T.Nodup → T.length = t →
      degree D T = packingLoad old T + degree E T := by
  induction old generalizing D with
  | nil =>
    have mass : degree D [] = (t+1)*m := by
      simpa only [List.length_nil, Nat.zero_add] using p.mass
    refine ⟨D, ⟨p.uniform, p.divisible, mass⟩, ?_⟩
    intro T _ _
    change degree D T = 0 + degree D T
    rw [Nat.zero_add]
  | cons B old ih =>
    obtain ⟨nd, len⟩ := valid B List.mem_cons_self
    have rim : Rim D B := by
      intro a ha
      have size : (B.erase a).length = t := by
        rw [List.length_erase_of_mem ha, len, Nat.add_sub_cancel]
      have sub : B.erase a ⊆ B := List.erase_subset
      have used := fits (B.erase a) (nd.erase a) size
      rw [packingLoad_cons, ite_eq_left sub] at used
      omega
    obtain ⟨F, uniform, cut⟩ := take_column (B := B) p.uniform ⟨nd, len, rim⟩
    have div : Divisible t F := by
      intro I hi le
      have hd := p.divisible I hi le
      rw [cut I hi le, Nat.add_comm (degree F I)] at hd
      have piece : t+1-I.length ∣ (if I ⊆ B then t+1-I.length else 0) := by
        by_cases sub : I ⊆ B
        · rw [ite_eq_left sub]
          exact Nat.dvd_refl _
        · rw [ite_eq_right sub]
          exact Nat.dvd_zero _
      exact (Nat.dvd_add_iff_right piece).mpr hd
    have mass : degree F [] = (t+1) * (old.length + m) := by
      have count : (B :: old).length + m = old.length + m + 1 := by
        rw [List.length_cons]
        omega
      have before := p.mass
      rw [count, Nat.mul_add (t+1) (old.length + m) 1, Nat.mul_one] at before
      have after := cut [] List.nodup_nil (Nat.zero_le _)
      rw [ite_eq_left (List.nil_subset B), List.length_nil, Nat.sub_zero] at after
      omega
    have face (T : List α) (hT : T.Nodup) (sz : T.length = t) :
        degree D T = degree F T + (if T ⊆ B then 1 else 0) := by
      have eq := cut T hT (Nat.le_of_eq sz)
      rw [show t+1-T.length = 1 by omega] at eq
      exact eq
    have tail : ∀ T : List α, T.Nodup → T.length = t → packingLoad old T ≤ degree F T := by
      intro T hT sz
      have h := fits T hT sz
      rw [packingLoad_cons, face T hT sz] at h
      omega
    obtain ⟨E, target, residual⟩ := ih F ⟨uniform, div, mass⟩
      (fun C hC => valid C (List.mem_cons_of_mem B hC)) tail
    refine ⟨E, target, ?_⟩
    intro T hT sz
    rw [packingLoad_cons, face T hT sz, residual T hT sz]
    omega

/-- Available t-faces may have different capacities. Only the original
    capacity table and the proposed prefix are inputs. -/
theorem complete_prescribed {t m : Nat} {D : Rows α} {old : List (List α)}
    (p : Profile t (old.length + m) D)
    (valid : ∀ B ∈ old, B.Nodup ∧ B.length = t+1)
    (fits : ∀ T : List α, T.Nodup → T.length = t → packingLoad old T ≤ degree D T)
    (small : m < t) :
    ∃ added : List (List α), added.length = m ∧
      Realizes t (old.length + m) D (old ++ added) := by
  obtain ⟨E, hp, balance⟩ := remove_prefix t m old D p valid fits
  obtain ⟨added, size, newBlocks, newFaces⟩ := decompose hp small
  refine ⟨added, size, ?_, ?_, ?_⟩
  · rw [List.length_append, size]
  · intro B hb
    rcases List.mem_append.mp hb with ho | hn
    · exact valid B ho
    · exact newBlocks B hn
  · intro T ht len
    change degree D T = packingLoad (old ++ added) T
    rw [packingLoad_append, balance T ht len]
    exact congrArg (fun q => packingLoad old T + q) (newFaces T ht len)

/-- Complete a packing in the full unit table. The old ordered list is
    literally the prefix of the returned design, including when m = 0. -/
theorem complete_packing {t m : Nat} {D : Rows α} {old : List (List α)}
    (u : Uniform t D) (div : Divisible t D)
    (full : ∀ T : List α, T.Nodup → T.length = t → degree D T = 1)
    (mass : degree D [] = (t+1) * (old.length + m))
    (valid : ∀ B ∈ old, B.Nodup ∧ B.length = t+1)
    (pack : ∀ T : List α, T.Nodup → T.length = t → packingLoad old T ≤ 1)
    (small : m < t) :
    ∃ added : List (List α), added.length = m ∧
      (old ++ added).length = old.length + m ∧
      (∀ B ∈ old ++ added, B.Nodup ∧ B.length = t+1) ∧
      ∀ T : List α, T.Nodup → T.length = t → packingLoad (old ++ added) T = 1 := by
  have fits (T : List α) (ht : T.Nodup) (sz : T.length = t) :
      packingLoad old T ≤ degree D T := by
    rw [full T ht sz]
    exact pack T ht sz
  obtain ⟨added, size, len, blocks, rows⟩ :=
    complete_prescribed (t := t) (m := m) (old := old) (D := D) ⟨u, div, mass⟩ valid fits small
  refine ⟨added, size, len, blocks, ?_⟩
  intro T ht sz
  exact (rows T ht sz).symm.trans (full T ht sz)

end SparsePacking
