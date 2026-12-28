module

public import Lemma039.CenterBounds

@[expose] public section

open Finset
namespace LatinGrid
namespace Strip
variable {n w : ℕ}

def nudge (a : ℕ) (u : Coin w) := if a < reach u then (w:ℚ) else 0

theorem nudge_mean (hw : 0 < w) (a : ℕ) :
    avg (nudge (w:=w) a) = (↑(w-1-2*a:ℕ):ℚ)/2 := by
  have h : univ.filter (fun u : Coin w => a < reach u) = sectionAt (2*w) 0 (w-1-2*a) := by
    ext u
    rw [mem_filter,sectionAt,mem_filter]
    simp only [reach,mem_univ,true_and,Nat.zero_le]
    change a+1 ≤ (w-u.val)/2 ↔ u.val < w-1-2*a
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),Nat.lt_sub_iff_add_lt,Nat.lt_sub_iff_add_lt]
    omega
  unfold avg nudge
  rw [← sum_filter,sum_const,nsmul_eq_mul,h,section_card (by omega),Nat.sub_zero,Fintype.card_fin]
  push_cast
  field_simp

theorem nudge_gap (hw : 0 < w) (a b : ℕ) (he : a+b+1 = w) :
    avg (nudge (w:=w) a) - avg (nudge (w:=w) b) = ((b:ℚ)-a)/2 := by
  rw [nudge_mean hw,nudge_mean hw,
    show w-1-2*a = b-a by omega, show w-1-2*b = a-b by omega]
  rcases le_total a b with h|h
  · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    ring
  · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    ring

variable (g : Strip n w)

theorem shift_linear (p : Fin n) (h : inside (3*w) p) (u : Coin w) :
    g.shift p u =
      (g.center (g.base p) - p.val) - nudge (p.val - g.lo (g.base p)) u +
        nudge (g.hi (g.base p) - 1 - p.val) u := by
  let d := g.base p
  have hd : 0 < d.val ∧ d.val+1 < g.last := g.inner p h
  have hp : g.lo d ≤ p.val ∧ p.val < g.hi d := g.base_spec p
  have h1 : g.flap d.val u = reach u := by rw [flap,ite_eq_left ⟨hd.1,by omega⟩]
  have h2 : g.flap (d.val+1) u = reach u := by rw [flap,ite_eq_left ⟨by omega,hd.2⟩]
  have he := g.safe d u
  rw [h1,h2] at he
  have ep : g.center d = g.center (g.prev d) + w :=
    g.center_next (g.prev_adj hd.1) (by omega)
  have en := g.center_next (g.next_adj (show d.val < g.last by omega)) (by
    rw [← g.next_adj (show d.val < g.last by omega)]
    exact hd.2)
  rw [shift,land]
  change g.center (if p.val < g.lo d + g.flap d.val u then g.prev d else
    if g.hi d - g.flap (d.val+1) u ≤ p.val then g.nextIdx d else d) - p.val =
      (g.center d - p.val) - nudge (p.val - g.lo d) u + nudge (g.hi d - 1 - p.val) u
  rw [h1,h2,nudge,nudge]
  split_ifs <;> first | exfalso; omega | linarith only [ep,en]

/-- Every interior old column is the expectation of its assigned center.
Boundary positions need no zero-mean assumption. -/
theorem shift_mean (p : Fin n) (h : inside (3*w) p) : avg (g.shift p) = 0 := by
  have : NeZero (2*w) := ⟨ne_of_gt (Nat.mul_pos (by decide) g.pos)⟩
  have hd := g.inner p h
  have hp := g.base_spec p
  have he : g.hi (g.base p) = g.lo (g.base p)+w := by rw [hi,ite_eq_left (by omega)]
  have gap := nudge_gap g.pos (p.val - g.lo (g.base p)) (g.hi (g.base p)-1-p.val) (by omega)
  rw [Nat.cast_sub hp.1, Nat.cast_sub (by omega : p.val ≤ g.hi (g.base p)-1),
    Nat.cast_sub (by omega : 1 ≤ g.hi (g.base p)), Nat.cast_one] at gap
  change avg (fun u => g.shift p u) = 0
  simp only [g.shift_linear p h,ave_add,ave_sub,ave_const,center]
  linarith only [gap]

end Strip
end LatinGrid
