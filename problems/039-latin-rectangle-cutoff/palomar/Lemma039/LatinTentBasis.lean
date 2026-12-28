module

public import Lemma039.LatinSignals

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {E : Type*} [Fintype E] {S : Finset ℝ} {J : ℝ}

def radius (J : ℝ) := 1 / (4*J^2)
def site (J : ℝ) (i : E) := basepoint (radius J) ((Fintype.equivFin E) i).val
def basis (J : ℝ) (i : E) (t : ℝ) := 4*J^3 * reflected (site J i) (radius J) t
def basisCuts (E : Type*) [Fintype E] (J : ℝ) :=
  univ.biUnion fun i : E => bothCuts (site J i) (radius J)

theorem radius_pos (j : 0 < J) : 0 < radius J := by unfold radius; positivity

theorem place (j : 0 < J) (size : (Fintype.card E : ℝ) ≤ J^2) (i : E) :
    0 ≤ site J i ∧ site J i + 2 * radius J ≤ 1/2 := by
  have e : (((Fintype.equivFin E) i).val:ℝ) + 1 ≤ Fintype.card E := by
    exact_mod_cast (Fintype.equivFin E i).isLt
  unfold site basepoint radius
  refine ⟨by positivity, ?_⟩
  field_simp
  linarith only [e,size]

theorem basis_ends (j : 0 < J) (size : (Fintype.card E : ℝ) ≤ J^2) (i : E) :
    basis J i 0 = 0 ∧ basis J i 1 = 0 := by
  have e := reflected_ends (place j size i).1 (place j size i).2
  simp only [basis,e.1,e.2,mul_zero,and_self]

theorem basis_lip (j : 0 < J) (i : E) (u v : ℝ) :
    |basis J i v - basis J i u| ≤ (8*J^3) * |v-u| := by
  rw [basis,basis, ← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 4*J^3)]
  refine (mul_le_mul_of_nonneg_left (reflected_lip _ _ _ _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem basis_moments (j : 0 < J) (size : (Fintype.card E : ℝ) ≤ J^2)
    (q : Rule S) (hc : basisCuts E J ⊆ S) (i : E) :
    q.val (fun t => (1-2*t)*basis J i t) = 0 ∧
    q.val (fun t => basis J i t ^ 2) = 1/3 := by
  have sub : bothCuts (site J i) (radius J) ⊆ S :=
    fun _ hx => hc (mem_biUnion.mpr ⟨i,mem_univ i,hx⟩)
  have e := reflected_moments q (radius_pos j) (place j size i).1 (place j size i).2 sub
  constructor
  · simp only [basis,mul_left_comm _ (4*J^3),q.mul,e.1,mul_zero]
  · simp only [basis,mul_pow,q.mul,e.2]
    unfold radius
    field_simp

theorem basis_cross (j : 0 < J) (size : (Fintype.card E : ℝ) ≤ J^2)
    (i l : E) (ne : i ≠ l) (t : ℝ) : basis J i t * basis J l t = 0 := by
  have ni : (Fintype.equivFin E i).val ≠ (Fintype.equivFin E l).val :=
    fun e => ne ((Fintype.equivFin E).injective (Fin.ext e))
  have h := reflected_off (radius_pos j) (place j size i).2 (place j size l).2 ni t
  unfold basis site
  rw [mul_mul_mul_comm,h,mul_zero]

theorem basis_gram [DecidableEq E] (j : 0 < J) (size : (Fintype.card E : ℝ) ≤ J^2)
    (q : Rule S) (hc : basisCuts E J ⊆ S) (i l : E) :
    q.val (fun t => basis J i t * basis J l t) = delta i l / 3 := by
  by_cases h : i = l
  · subst l
    simp only [← sq,delta_self,(basis_moments j size q hc i).2]
  · have e : (fun t => basis J i t * basis J l t) = 0 := funext (basis_cross j size i l h)
    rw [e,map_zero]
    simp [delta,h]

end LatinCalibration
end
