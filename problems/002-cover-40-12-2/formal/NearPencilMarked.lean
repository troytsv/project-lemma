import NearPencilPopulation
import PencilMarked

namespace CoverForty.CoreExtend
open Finset Incidence PencilRows

/-- These are respectively the second three-double and first four-double marked
layouts. In both, the three doubled rays are 113, 897 and 7169. -/
def nearLayout (four : Bool) : Masks 5 :=
  if four then ![113,897,1170,7169,15] else ![15,1170,113,897,7169]

private def rayIndex (four : Bool) : Fin 4 → Fin 5 :=
  if four then ![4,0,1,3] else ![0,2,3,4]

private theorem near_slots {D : Blocks} (a : Fin 4 → Point) (ar : ∀ j, row D (a j) = ray j)
    (dou : ∀ j ≠ 0, ray j ∈ ElevenCore.doubledTypes D) :
    ∃ s : Fin 7 ↪ Point, NearRays D s := by
  classical
  have extra (j : Fin 4) : ∃ z, row D z = ray j ∧ (j ≠ 0 → z ≠ a j) := by
    by_cases h : j = 0
    · exact ⟨a j,ar j,by simp [h]⟩
    obtain ⟨_,x,y,ne,hx,hy⟩ := ElevenCore.mem_doubledTypes.mp (dou j h)
    by_cases eq : x = a j
    · exact ⟨y,hy,fun _ => eq ▸ ne.symm⟩
    · exact ⟨x,hx,fun _ => eq⟩
  choose b br different using extra
  let g (u : Fin 7) := if u.val < 4 then a (nearLabel u) else b (nearLabel u)
  have rg (u : Fin 7) : row D (g u) = ray (nearLabel u) := by
    simp only [g]; split_ifs <;> first | apply ar | apply br
  have injRay : Function.Injective ray := by unfold Function.Injective; decide +kernel
  have high : ∀ u : Fin 7, ¬u.val < 4 → nearLabel u ≠ 0 := by decide +kernel
  have code : ∀ u v : Fin 7, nearLabel u = nearLabel v → (u.val < 4 ↔ v.val < 4) → u = v := by decide +kernel
  have inj : Function.Injective g := by
    intro u v e
    have same := injRay ((rg u).symm.trans ((congrArg (row D) e).trans (rg v)))
    apply code u v same
    by_cases hu : u.val < 4 <;> by_cases hv : v.val < 4
    · simp [hu,hv]
    · simp [g,hu,hv,same] at e
      exact False.elim (different _ (high v hv) e.symm)
    · simp [g,hu,hv,← same] at e
      exact False.elim (different _ (high u hu) e)
    · simp [hu,hv]
  exact ⟨⟨g,inj⟩,rg⟩

/-- Bounds on physical rank-four points in the actual normalized central block,
for either marking and any permutation of the original fifteen blocks. -/
theorem near_marked_center_population {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (four : Bool)
    (count : (ElevenCore.doubledTypes B).card = if four then 4 else 3)
    (τ : Equiv.Perm Block) (p : Fin 5 ↪ Point)
    (align : ∀ i, row (relabel B τ) (p i) = decode (nearLayout four) i)
    (color : ∀ i, row B (p i) ∈ ElevenCore.doubledTypes B ↔ (if four then i ≠ 4 else 2 ≤ i.val)) :
    let D := relabel B τ
    (if four then 11 else 12) ≤ (low D ∩ D 0).card ∧
      (lowWords D).card ≤ 8 ∧ ∃ s : Fin 7 ↪ Point, NearRays D s ∧
        ∃ x ∈ nearCenters D s, rank D x = 4 ∧ (x ∉ D 13 ∨ x ∉ D 14) := by
  let D := relabel B τ
  let a (j : Fin 4) := p (rayIndex four j)
  have ar (j : Fin 4) : row D (a j) = ray j := (align _).trans
    ((by decide +kernel : ∀ b : Bool, ∀ k, decode (nearLayout b) (rayIndex b k) = ray k) four j)
  have dou (j : Fin 4) (ne : j ≠ 0) : ray j ∈ ElevenCore.doubledTypes D := by
    have idx := (by decide +kernel : ∀ b : Bool, ∀ k : Fin 4, k ≠ 0 →
      (if b then rayIndex b k ≠ 4 else 2 ≤ (rayIndex b k).val)) four j ne
    obtain ⟨_,x,y,xy,rx,ry⟩ := ElevenCore.mem_doubledTypes.mp ((color _).mpr idx)
    have lift (z : Point) (hr : row B z = row B (a j)) : row D z = ray j := by
      rw [show row D z = _ from relabel_row B τ z,hr,← relabel_row]
      exact ar j
    exact ElevenCore.mem_doubledTypes.mpr
      ⟨(by decide +kernel : ∀ k, (ray k).card = 4) j,x,y,xy,lift _ rx,lift _ ry⟩
  obtain ⟨s,r⟩ := near_slots a ar dou
  have df (i : Block) : (D i).card = 12 := full (τ.symm i)
  have dc := relabel_cov cov τ
  have pop := near_center_lows df dc r
  have d : (ElevenCore.doubledTypes D).card = (if four then 4 else 3) :=
    (relabel_doubled_card B τ).trans count
  refine ⟨?_,pencil_words_le_eight df dc a ar,s,r,near_spare_omission df dc r⟩
  change (if four then 11 else 12) ≤ (low D ∩ D 0).card
  cases four <;> simp at d ⊢ <;> omega

#print axioms near_marked_center_population
end CoverForty.CoreExtend
