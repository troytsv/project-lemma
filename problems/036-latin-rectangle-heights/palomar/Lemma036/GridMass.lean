module

public import Lemma036.RankBit

@[expose] public section

open Finset
namespace LatinGrid
variable {k n m a b : ℕ} [NeZero m] [NeZero a] [NeZero b]

noncomputable def groupMass (x : Fin n) (g : Draw m n) :=
  ∑ j, |((placed g j x).val:ℚ) - idealPoint n (g x) j|

theorem mean_group_mass (x : Fin n) (hk : 0 < k) :
    avg (groupMass (m:=m) x) ≤ (m:ℚ) + n + m*((n+(k:ℚ)^2)/(2*k)) := by
  have hm := NeZero.pos m
  unfold groupMass
  rw [ave_sum]
  refine (sum_le_sum fun j _ => rank_expected x j hk).trans_eq ?_
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  field_simp

theorem grid_mass_formula (e : Fin k ≃ GroupIndex a b) (z : Choices a b n) :
    mass (stack e z) (grid e z) = ∑ x, (groupMass x z.1 + groupMass x z.2) := by
  rw [mass,sum_comm]
  apply sum_congr rfl
  intro x _
  let pos := Sum.elim (placed z.1) (placed z.2)
  let T := Sum.elim (idealPoint n (z.1 x)) (idealPoint n (z.2 x))
  exact stack_sum e (fun s => |((pos s x).val:ℚ) - T s|)

theorem mean_grid_mass (hk : 0 < k) (hkn : 2*k ≤ n)
    (h : a+b=k) (e : Fin k ≃ GroupIndex a b) :
    avg (fun z : Choices a b n => mass (stack e z) (grid e z)) ≤
      (n:ℚ)*(3*(n:ℚ)+(k:ℚ)^2) := by
  have hcast : (a:ℚ)+b = k := by exact_mod_cast h
  have upper : (2:ℚ)*k ≤ n := by exact_mod_cast hkn
  have u (x : Fin n) :
      avg (fun z : Choices a b n => groupMass x z.1 + groupMass x z.2) ≤ 3*(n:ℚ)+(k:ℚ)^2 := by
    rw [avg_product_add]
    refine (add_le_add (mean_group_mass x hk) (mean_group_mass x hk)).trans ?_
    let c := (n+(k:ℚ)^2)/(2*k)
    have heq : ((a:ℚ)+b)*c = (n+(k:ℚ)^2)/2 := by
      rw [hcast]
      unfold c
      field_simp
    unfold c at heq
    linarith only [hcast,upper,heq,sq_nonneg (k:ℚ)]
  simp_rw [grid_mass_formula,ave_sum]
  refine (sum_le_sum (fun x _ => u x)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem grid_marks [NeZero k] (hkn : 2*k ≤ n)
    (h : a+b=k) (e : Fin k ≃ GroupIndex a b) :
    avg (fun z : Choices a b n => avg (fun ω =>
      (#(marks (stack e z) (grid e z) ω):ℚ))) ≤ 6*(k:ℚ)^2+7*n := by
  have hk := NeZero.pos k
  have hn : 0 < n := by omega
  refine (ave_mono (fun z : Choices a b n =>
    mean_marks _ (grid_spaced h hn e z) hn)).trans ?_
  rw [ave_add,ave_const,ave_mul]
  have ht := mul_le_mul_of_nonneg_left (mean_grid_mass hk hkn h e)
    (show 0 ≤ (2:ℚ)/n by positivity)
  refine (add_le_add_right ht _).trans_eq ?_
  field_simp
  ring

end LatinGrid
