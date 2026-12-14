module

public import Design012.SetIncidence
public import Design012.PointRotation
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace Design13

def standard : Equiv.Perm (Fin 13) := ([0,1,2,3,4] : List (Fin 13)).formPerm

theorem standard_predecessor : ∀ i : Fin 13, (standard.symm i).val = predecessor i.val := by
  decide +kernel

theorem decoded_rotation (q : PointSet) : decode (fiveCycle q).val = (decode q.val).map standard.toEmbedding := by
  ext i
  rw [mem_decode, Finset.mem_map_equiv, mem_decode, rotation_at, standard_predecessor]

theorem standard_isCycle : standard.IsCycle := by
  have gen : ∀ i : Fin 13, standard i ≠ i → ∃ k : Fin 5, (standard^k.val) 0 = i := by decide +kernel
  refine ⟨0, by decide +kernel, ?_⟩
  intro y hy
  obtain ⟨k,hk⟩ := gen y hy
  exact ⟨(k.val : Int), by simpa using hk⟩

theorem standard_support : standard.support.card = 5 := by decide +kernel

theorem congr_isCycle {α β : Type*} (e : α ≃ β) (p : Equiv.Perm α) (hp : p.IsCycle) :
    (e.permCongr p).IsCycle := by
  obtain ⟨x, hx, hxy⟩ := hp
  refine ⟨e x, by simpa [Equiv.permCongr_apply] using hx, ?_⟩
  intro z hz
  obtain ⟨y, rfl⟩ := e.surjective z
  obtain ⟨k,hk⟩ := hxy (y:=y) (by simpa [Equiv.permCongr_apply] using hz)
  refine ⟨k, ?_⟩
  change (e.permCongrHom p ^ k) (e x) = e y
  rw [← map_zpow]
  change e ((p^k) (e.symm (e x))) = e y
  rw [e.symm_apply_apply, hk]

theorem congr_support {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (p : Equiv.Perm α) : (e.permCongr p).support = p.support.map e.toEmbedding := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp [Equiv.Perm.mem_support, Equiv.permCongr_apply]

theorem coordinates {α : Type*} [Fintype α] [DecidableEq α] (ha : Fintype.card α = 13)
    (g : Equiv.Perm α) (hc : g.IsCycle) (h5 : g.support.card = 5) :
    ∃ e : Fin 13 ≃ α, ∀ i, g (e i) = e (standard i) := by
  let a := (Fintype.equivFinOfCardEq ha).symm
  have hty : (a.permCongr standard).cycleType = g.cycleType := by
    rw [(congr_isCycle a standard standard_isCycle).cycleType, hc.cycleType, congr_support,
      Finset.card_map, standard_support, h5]
  obtain ⟨t, ht⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hty)
  refine ⟨a.trans t, fun i => ?_⟩
  rw [← ht]
  simp [Equiv.Perm.mul_apply, Equiv.permCongr_apply]

theorem transport_design {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (D : Finset (Finset α)) (hd : IsFourBlockDesign D) :
    IsFourBlockDesign (D.map e.finsetCongr.toEmbedding) := by
  constructor
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp hB
    simpa [Equiv.finsetCongr_apply] using hd.1 A hA
  · intro Q hQ
    obtain ⟨R,rfl⟩ := e.finsetCongr.surjective Q
    have hh := hd.2 R (by simpa [Equiv.finsetCongr_apply] using hQ)
    rw [Finset.filter_map, Finset.card_map]
    simpa [Function.comp_def, Equiv.finsetCongr_apply] using hh

/-- A simple design on any thirteen-point type excludes every single cycle moving five points. -/
theorem arbitrary_cycle_exclusion {α : Type*} [Fintype α] [DecidableEq α]
    (ha : Fintype.card α = 13) (D : Finset (Finset α)) (hd : IsFourBlockDesign D)
    (g : Equiv.Perm α) (hc : g.IsCycle) (h5 : g.support.card = 5)
    (hg : ∀ B : Finset α, B.map g.toEmbedding ∈ D ↔ B ∈ D) : False := by
  obtain ⟨e, hcomm⟩ := coordinates ha g hc h5
  let D' := D.map e.symm.finsetCongr.toEmbedding
  have hd' : IsFourBlockDesign D' := transport_design e.symm D hd
  apply physical_exclusion _ (mask_design D' hd')
  intro q
  simp only [decide_eq_decide]
  have compare (S : Finset (Fin 13)) : S ∈ D' ↔ S.map e.toEmbedding ∈ D := by
    rw [show D' = _ from rfl, Finset.mem_map_equiv]
    rfl
  rw [decoded_rotation, compare, compare]
  have acts (S : Finset (Fin 13)) : (S.map standard.toEmbedding).map e.toEmbedding =
      (S.map e.toEmbedding).map g.toEmbedding := by
    exact Finset.map_comm (fun x => (hcomm x).symm)
  rw [acts, hg]

#print axioms arbitrary_cycle_exclusion

/-- Universe-zero contract for the project gate. The underlying theorem is universe-polymorphic. -/
theorem finite_point_exclusion {α : Type} [Fintype α] [DecidableEq α]
    (ha : Fintype.card α = 13) (D : Finset (Finset α)) (hd : IsFourBlockDesign D)
    (g : Equiv.Perm α) (hc : g.IsCycle) (h5 : g.support.card = 5)
    (hg : ∀ B : Finset α, B.map g.toEmbedding ∈ D ↔ B ∈ D) : False :=
  arbitrary_cycle_exclusion ha D hd g hc h5 hg

end Design13
