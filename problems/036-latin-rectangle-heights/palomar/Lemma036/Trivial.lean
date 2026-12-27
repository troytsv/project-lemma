module

public import Lemma036.Painting

@[expose] public section

open Finset
namespace LatinGrid
variable {k n : ℕ}

theorem any_latin (h : k < n) : Nonempty (LatinRectangle.Rectangle k n) := by
  obtain ⟨R,_⟩ := realize_bins h (fun _ : Fin n => (0 : Fin 1))
    (fun _ _ => (0:Fin 1)) (fun _ _ => rfl) (by
      intro d _
      have e : d = 0 := Subsingleton.elim _ _
      simpa [e] using h.le)
  exact ⟨R⟩

theorem raw_pair_max (R : LatinRectangle.Rectangle k n) (x y : Fin n) :
    |LatinRectangle.distance R x y - LatinRectangle.center k n| ≤ (k:ℚ)*n := by
  have hn : (1:ℚ) ≤ n := by exact_mod_cast Fin.pos x
  have hd : LatinRectangle.distance R x y ≤ (k:ℚ)*n := by
    have hb (p q : Fin n) : |(p.val:ℚ)-q.val| ≤ n := by
      have hp : (p.val:ℚ) ≤ n := by exact_mod_cast p.isLt.le
      have hq : (q.val:ℚ) ≤ n := by exact_mod_cast q.isLt.le
      apply abs_le.mpr
      constructor <;> linarith only [hp,hq,Nat.cast_nonneg (α:=ℚ) p.val,Nat.cast_nonneg (α:=ℚ) q.val]
    refine (sum_le_sum (s:=univ) fun i _ => hb (R.pos i x) (R.pos i y)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h0 : 0 ≤ LatinRectangle.distance R x y := sum_nonneg fun _ _ => abs_nonneg _
  have hc : LatinRectangle.center k n ≤ (k:ℚ)*n := by
    unfold LatinRectangle.center
    linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℚ) k),
      show 0 ≤ (k:ℚ)*n by positivity]
  have hh : 0 ≤ LatinRectangle.center k n := by unfold LatinRectangle.center; positivity
  exact abs_le.mpr ⟨by linarith only [h0,hc], by linarith only [hd,hh]⟩

theorem basic_bound (h : k < n) :
    ∃ R : LatinRectangle.Rectangle k n, LatinRectangle.imbalance R ≤ (n:ℚ)^4 := by
  obtain ⟨R⟩ := any_latin h
  refine ⟨R,?_⟩
  have he (x y : Fin n) :
      (if x < y then |LatinRectangle.distance R x y - LatinRectangle.center k n| else 0) ≤
        (k:ℚ)*n := by
    split
    · exact raw_pair_max _ _ _
    · positivity
  refine (sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => he x y).trans ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have hq : (k:ℚ) ≤ n := by exact_mod_cast h.le
  linarith only [mul_le_mul_of_nonneg_right hq (show 0 ≤ (n:ℚ)^3 by positivity)]

end LatinGrid
