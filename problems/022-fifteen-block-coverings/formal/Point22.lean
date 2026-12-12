import Core15

open Finset
namespace Stars15.Grid

abbrev Point := Fin 3 × Fin 3
abbrev Cell := Fin 4 × Fin 3
abbrev Index := Point ⊕ Cell

def line (r : Fin 4) (i : Fin 3) : Site := Fin.ofNat 15 (3*r.val+i.val)
def extra (i : Fin 3) : Site := Fin.ofNat 15 (12+i.val)
def point (p : Point) : Edge :=
  {line 0 p.1, line 1 p.2, line 2 (p.1+p.2), line 3 (p.1-p.2)}
def cell (c : Cell) : Edge :=
  {line c.1 0, line c.1 1, line c.1 2, extra (c.2+1), extra (c.2+2)}
def code : Index → Edge := Sum.elim point cell

theorem labels : ∀ x : Site, (∃ r j, x = line r j) ∨ (∃ j, x = extra j) := by decide +kernel
theorem line_points : ∀ r j, (univ.filter fun p : Point => line r j ∈ point p).card = 3 := by decide +kernel
theorem extra_points : ∀ j p, extra j ∉ point p := by decide +kernel
theorem line_cell : ∀ r j c, line r j ∈ cell c ↔ c.1 = r := by decide +kernel
theorem extra_cell : ∀ j c, extra j ∈ cell c ↔ c.2 ≠ j := by decide +kernel
theorem point_size : ∀ p, (point p).card = 4 := by decide +kernel
theorem cell_size : ∀ c, (cell c).card = 5 := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem distinct : ∀ i j : Index, code i = code j → i = j := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem meet : ∀ i j : Index, (code i ∩ code j).Nonempty := by decide +kernel

end Stars15.Grid
