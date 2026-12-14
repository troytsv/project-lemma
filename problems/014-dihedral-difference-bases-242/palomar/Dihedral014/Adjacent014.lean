module

public import Dihedral014.PhysicalSpan014
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Span014
open Finset
variable {n : ℕ} [NeZero n] {A B : Finset (ZMod n)}

def deficit (m : ℕ) (c : Cycle n B) (i : ℕ) :=
  m - (c.point (i+1) - c.point i)

theorem deficit_sum {m h t : ℕ} (c : Cycle n B) (hm : m=A.card+h)
    (ht : n+t=A.card*B.card) (gap : ∀ i, c.point (i+1) ≤ c.point i+m) :
    ∑ i : Fin B.card, (deficit m c i + deficit m c (i.val+1)) = 2*(B.card*h+t) := by
  let d := deficit m c
  have hs : (∑ i ∈ range B.card, d i) + (∑ i ∈ range B.card,
      (c.point (i+1) - c.point i)) = B.card*m := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range B.card, m := by
        apply sum_congr rfl
        intro i _
        dsimp [d,deficit]
        have := gap i
        omega
      _ = _ := by simp
  rw [sum_range_tsub c.increasing.monotone, ← Nat.zero_add B.card, c.period 0] at hs
  simp only [Nat.zero_add,Nat.add_sub_cancel_left] at hs
  have pd : d B.card = d 0 := by
    dsimp [d,deficit]
    rw [Nat.add_comm B.card 1, c.period 1, ← Nat.zero_add B.card, c.period 0]
    omega
  have a := sum_range_succ d B.card
  have b := sum_range_succ' d B.card
  rw [pd] at a
  change (∑ i : Fin B.card, (d i + d (i.val+1))) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => d j + d (j+1))]
  simp only [sum_add_distrib]
  rw [hm, Nat.mul_add, Nat.mul_comm B.card A.card, ← ht] at hs
  omega

private theorem deficit_pair {x y z m k : ℕ} (xy : x ≤ y) (yz : y ≤ z)
    (gx : y ≤ x+m) (gy : z ≤ y+m) (ends : z=x+k) :
    (m-(y-x)) + (m-(z-y)) + k = 2*m := by omega

/-- Every short rotation above the hull length must be an arc of exactly two gaps. -/
theorem adjacent_at {m t k : ℕ} (c : Cycle n B)
    (interval : ∀ a ∈ A, ZMod.val a < m) (mix : Mixed A B) (same : Same A B)
    (hmk : m < k) (hkn : k+m ≤ n) (hb : 4 ≤ B.card)
    (ht : n+t=A.card*B.card) (hlocal : k+m+t < 4*A.card) :
    ∃ i : Fin B.card, deficit m c i + deficit m c (i.val+1) + k = 2*m := by
  have gap := max_gap c interval mix
  obtain ⟨x,hx,y,hy,he⟩ : ∃ x ∈ B, ∃ y ∈ B, x-y = (k : ZMod n) := by
    rcases same (k : ZMod n) with ⟨x,hx,y,hy,he⟩ | ok
    · have lin : x = ((k+y.val : ℕ) : ZMod n) := by
        simpa using (sub_eq_iff_eq_add.mp he)
      have eqv := congrArg ZMod.val lin
      have ylt := interval y hy
      rw [ZMod.val_natCast_of_lt (by omega)] at eqv
      have := interval x hx
      omega
    · exact ok
  obtain ⟨i,hi⟩ := c.complete y.val (by simpa using hy)
  have gi : (c.point i : ZMod n) = y := by simp [hi]
  have cj : ((c.point i+k : ℕ) : ZMod n) = x := by
    rw [Nat.cast_add,gi,add_comm]
    exact (sub_eq_iff_eq_add.mp he).symm
  obtain ⟨j,hj⟩ := c.complete (c.point i+k) (cj ▸ hx)
  obtain ⟨a₀,ha₀,_⟩ := mix 0
  have hpos := interval a₀ ha₀
  have notThree : j < i+3 := by
    by_contra! le
    have ends := c.increasing.monotone le
    rw [hj] at ends
    have bound := four_centers c (by omega : k < n) ends interval mix
    have ar := congrArg (fun b : ℕ => A.card*b) (Nat.sub_add_cancel hb)
    change A.card * (B.card-4+4) = A.card*B.card at ar
    rw [Nat.mul_add] at ar
    omega
  have two : j=i+2 := by
    by_contra ne
    have e := c.increasing.monotone (show j ≤ i+1 by omega)
    have := gap i
    omega
  have ib : i < B.card := by
    by_contra! ge
    have lim := c.increasing.monotone ge
    have later := c.period 0
    have small := y.val_lt
    simp only [Nat.zero_add] at later
    omega
  refine ⟨⟨i,ib⟩, ?_⟩
  dsimp [deficit]
  have a := c.increasing.monotone (Nat.le_succ i)
  have b := c.increasing.monotone (Nat.le_succ (i+1))
  have ga := gap i
  have gb := gap (i+1)
  rw [two] at hj
  exact deficit_pair a b ga gb hj

end Span014
