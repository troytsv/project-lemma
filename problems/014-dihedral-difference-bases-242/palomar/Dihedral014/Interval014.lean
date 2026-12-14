module

public import Dihedral014.Adjacent014
public import Dihedral014.GapBound014

@[expose] public section

namespace Span014
open Finset

/-- Sharpness of the mixed product forces a family of consecutive deficit sums. -/
theorem physical_polynomial {n : ℕ} [NeZero n] {A B : Finset (ZMod n)}
    {m h t : ℕ} (hm : m=A.card+h) (small : 3*m ≤ n) (hb : 4 ≤ B.card)
    (ht : n+t=A.card*B.card) (interval : ∀ a ∈ A, ZMod.val a < m)
    (mix : Mixed A B) (same : Same A B) :
    m^2 ≤ (3*m+t-4*A.card)*(3*m+t-4*A.card+1) + m + 4*(B.card*h+t) := by
  let c := listCycle B (by omega)
  let v (i : Fin B.card) := deficit m c i + deficit m c (i.val+1)
  have cover : ∀ q, 3*m+t-4*A.card < q → q < m → ∃ i, v i=q := by
    intro q lo hi
    let k := 2*m-q
    have dist : k+q=2*m := by dsimp [k]; omega
    obtain ⟨i,hv⟩ := adjacent_at c interval mix same (by omega : m < k)
      (by omega) hb ht (by omega)
    exact ⟨i, by dsimp [v]; omega⟩
  have total := deficit_sum c hm ht (max_gap c interval mix)
  have mono := GapBound014.triangular_cover B.card m (3*m+t-4*A.card) v cover
  change (∑ i, v i) = _ at total
  rw [total] at mono
  omega

theorem prime_square_span {p a b m h r : ℕ} (hp : 11 ≤ p)
    {A B : Finset (ZMod (p*p))}
    (ac : A.card=a) (bc : B.card=b) (hm : m=a+h)
    (parts : (a+r=p ∧ b=p+1+r) ∨ (b+r=p ∧ a=p+1+r))
    (prod : p*p ≤ a*b) (interval : ∀ x ∈ A, ZMod.val x < m)
    (mix : Mixed A B) (same : Same A B) :
    r*(r+1) ≤ p ∧ p ≤ 4*h+3*r+7 := by
  let _ : NeZero (p*p) := ⟨by positivity⟩
  have sum : a+b=2*p+1 := by rcases parts with h|h <;> omega
  have bal : r*(r+1) ≤ p := by
    rcases parts with ⟨ra,rb⟩ | ⟨rb,ra⟩
    · rw [←ra,rb] at prod
      nlinarith
    · rw [←rb,ra] at prod
      nlinarith
  refine ⟨bal, ?_⟩
  by_cases small : 3*m ≤ p*p
  · let t := a*b-p*p
    have ht : p*p+t=a*b := by dsimp [t]; omega
    have ta : t ≤ a := by
      have sq : (0:ℤ) ≤ ((a:ℤ)-p)^2 := sq_nonneg _
      zify at sum ht ⊢
      nlinarith [congrArg (fun v : ℤ => a*v) sum]
    have b4 : 4 ≤ b := by
      by_contra! bad
      have le := Nat.mul_le_mul_left a (show b ≤ 3 by omega)
      nlinarith [Nat.mul_le_mul_right p hp]
    have poly := physical_polynomial (A:=A) (B:=B) (m:=m) (h:=h) (t:=t)
      (by omega) small (by omega) (by simpa [ac,bc] using ht) interval mix same
    rw [ac,bc] at poly
    have hh : 3*m+t-4*a ≤ 3*h := by omega
    have grow := Nat.mul_le_mul hh (Nat.add_le_add_right hh 1)
    have linear := GapBound014.linear_of_polynomial a b m h t hm ta (by omega)
    exact GapBound014.sharp_span p r a b h parts linear
  · nlinarith [Nat.mul_le_mul_right p hp]

end Span014
