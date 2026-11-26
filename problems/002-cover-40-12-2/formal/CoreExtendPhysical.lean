import CoreExtend
import ElevenCore

/-! Applying a linear row catalogue to physical doubled rank-four points. -/
namespace CoverForty.CoreExtend

open Finset Incidence

/-- Enumerate the physical copies in the order of a representative, after a
single permutation of the block coordinates. -/
theorem doubled_set_normalizes {n : ℕ} {catalogue : List (Masks n)}
    (checked : complete catalogue) {B : Blocks}
    (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    {D : Finset (Finset Block)} (hD : D ⊆ ElevenCore.doubledTypes B)
    (hn : D.card = n) :
    ∃ R ∈ catalogue, ∃ τ : Equiv.Perm Coord, ∃ slots : Fin n × Bool ↪ Point,
      (∀ j c, (row B (slots (j,c))).map τ.toEmbedding = decode R j) ∧
      (∀ T ∈ D, ∃ j, row B (slots (j,false)) = T) := by
  classical
  let e : Fin n ≃ D := Fintype.equivOfCardEq (by simpa using hn.symm)
  let L : Lines n := fun j => (e j).val
  have each (j : Fin n) := ElevenCore.mem_doubledTypes.mp (hD (e j).property)
  choose p q ne hp hq using fun j => (each j).2
  have size (j : Fin n) : (L j).card = 4 := (each j).1
  have rankP (j : Fin n) : rank B (p j) = 4 := by
    change (row B (p j)).card = 4
    rw [hp j]
    exact size j
  have line (i j : Fin n) (ij : i ≠ j) : (L i ∩ L j).card = 1 := by
    have hn : row B (p i) ≠ row B (p j) := by
      rw [hp i,hp j]
      exact fun eq => ij (e.injective (Subtype.ext eq))
    have h := doubled_rank_four_linear cap cov (p i) (q i) (p j) (q j)
      (rankP i) (rankP j) (ne i) (ne j) ((hq i).trans (hp i).symm) ((hq j).trans (hp j).symm) hn
    simpa [hits,hp i,hp j,L] using h
  obtain ⟨R,hR,σ,τ,hτ⟩ := checked L size line
  let atSlot (j : Fin n × Bool) : Point := if j.2 then q (σ.symm j.1) else p (σ.symm j.1)
  have rowSlot (j : Fin n × Bool) : row B (atSlot j) = L (σ.symm j.1) := by
    unfold atSlot
    split <;> simp [hp,hq,L]
  have injective : Function.Injective atSlot := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have support := congrArg (row B) eq
    rw [rowSlot,rowSlot] at support
    have ij : i = j := σ.symm.injective (e.injective (Subtype.ext support))
    subst j
    cases a <;> cases b
    · rfl
    · exact False.elim (ne _ (by simpa [atSlot] using eq))
    · exact False.elim (ne _ (by simpa [atSlot] using eq.symm))
    · rfl
  refine ⟨R,hR,τ,⟨atSlot,injective⟩,?_,?_⟩
  · intro j c
    change (row B (atSlot (j,c))).map τ.toEmbedding = _
    rw [rowSlot,hτ]
    simp
  · intro T hT
    obtain ⟨j,hj⟩ := e.surjective ⟨T,hT⟩
    refine ⟨σ j,?_⟩
    change row B (atSlot (σ j,false)) = _
    rw [rowSlot]
    simp only [Equiv.symm_apply_apply,L,hj]

#print axioms doubled_set_normalizes

end CoverForty.CoreExtend
