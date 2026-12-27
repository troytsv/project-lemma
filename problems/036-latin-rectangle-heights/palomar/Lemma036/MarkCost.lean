module

public import Lemma036.Mark

@[expose] public section

open Finset
namespace LatinGrid
variable {k n : ℕ} [NeZero k]

theorem hit_mean {P : Layout k n} {T : Grid k n} {i : Fin k} {x : Fin n}
    (hp : inside k (P i x)) :
    avg (fun ω => (#(hits P T ω i x):ℚ)) ≤ (#(rivals P T i x):ℚ) / (2*k) := by
  have h (ω) : (#(hits P T ω i x):ℚ) = ∑ j ∈ rivals P T i x,
      if shaken P ω j x = shaken P ω i x then (1:ℚ) else 0 := by
    rw [sum_boole]
    rfl
  simp_rw [h]
  rw [ave_sum]
  refine (sum_le_sum fun j hj => collision P (mem_erase.mp hj).1 hp).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  unfold rivals
  ring

omit [NeZero k] in
theorem mark_count (P : Layout k n) (T : Grid k n) (ω : Fin k → Leap k) :
    (#(marks P T ω):ℚ) = ∑ i, ∑ x, if (i,x) ∈ marks P T ω then (1:ℚ) else 0 := by
  have e := Fintype.sum_prod_type
    (fun t : Fin k × Fin n => if t ∈ marks P T ω then (1:ℚ) else 0)
  rw [← e,sum_boole]
  simp

theorem mark_mean (P : Layout k n) {T : Grid k n} (hT : Spaced T) (i : Fin k) (x : Fin n) :
    avg (fun ω => if (i,x) ∈ marks P T ω then (1:ℚ) else 0) ≤
      edge k (P i x) + (1/(k:ℚ) + 2*k/n) + (2/n) * err P T i x := by
  have hk := NeZero.pos k
  have hn := Fin.pos x
  have he : 0 ≤ err P T i x := abs_nonneg _
  by_cases hp : inside k (P i x)
  · have hb (ω) : (if (i,x) ∈ marks P T ω then (1:ℚ) else 0) ≤ #(hits P T ω i x) := by
      split
      next ht =>
        have h := (mem_filter.mp ht).2.resolve_left (not_not.mpr hp)
        exact_mod_cast (card_pos.mpr h)
      next => positivity
    have hv : (#(rivals P T i x):ℚ) ≤ 2 + 2*(2*k+2*err P T i x)*k/n :=
      (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans
        (hT x _ _ (by positivity))
    refine (ave_mono hb).trans ((hit_mean hp).trans
      ((div_le_div_of_nonneg_right hv (by positivity)).trans_eq ?_))
    rw [edge,ite_eq_left hp]
    field_simp
    ring
  · refine (ave_le (b:=1) (fun ω => ?_)).trans ?_
    · split <;> decide
    rw [edge,ite_eq_right hp,add_assoc]
    exact le_add_of_nonneg_right (by positivity)

def mass (P : Layout k n) (T : Grid k n) := ∑ i, ∑ x, err P T i x

theorem mean_marks (P : Layout k n) {T : Grid k n} (hT : Spaced T) (hn : 0 < n) :
    avg (fun ω => (#(marks P T ω):ℚ)) ≤ n + 4*(k:ℚ)^2 + (2/n)*mass P T := by
  have hk := NeZero.pos k
  have bound : (∑ i, ∑ x, edge k (P i x)) ≤ k*(2*(k:ℚ)) := by
    calc
      _ ≤ ∑ _i : Fin k, (2:ℚ)*k := by
        apply sum_le_sum
        intro i _
        rw [Equiv.sum_comp (P i) (edge k)]
        exact edge_count _ _
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [mark_count,ave_sum]
  refine (sum_le_sum fun i _ => sum_le_sum fun x _ => mark_mean P hT i x).trans ?_
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  have hc : (k:ℚ) * (n * (1/(k:ℚ) + 2*k/n)) = n+2*(k:ℚ)^2 := by
    field_simp
  unfold mass
  linarith only [bound,hc]

end LatinGrid
