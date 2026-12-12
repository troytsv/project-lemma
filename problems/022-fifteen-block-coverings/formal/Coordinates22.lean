import Axes22

open Finset
namespace Stars15.Grid.Chart
open Inverse
variable {z : Model} {c : Chart z} {h : Frame z}

theorem pair {i j : Fin 4} (ne : i ≠ j) {x y u v : Fin 3}
    (hi : c.coord h i x y = c.coord h i u v) (hj : c.coord h j x y = c.coord h j u v) :
    x = u ∧ y = v :=
  Prod.mk.inj ((c.atXY h).injective ((c.projection h ne).1 (Prod.ext hi hj)))

namespace Axes
variable (a : c.Axes h)
include a

theorem away {x y : Fin 3} (ny : y ≠ 0) : c.coord h 2 x y ≠ x := by
  intro e
  exact ny (pair (by decide : (2 : Fin 4) ≠ 0) (e.trans (a.base x).symm)
    ((c.xy h x y).1.trans (c.xy h x 0).1.symm)).2

theorem off {x y : Fin 3} (nx : x ≠ 0) (ny : y ≠ 0) (d : x ≠ y) :
    c.coord h 2 x y = x + y := by
  have rule : ∀ x y t : Fin 3, x ≠ 0 → y ≠ 0 → x ≠ y → t ≠ x → t ≠ y → t = x + y := by
    decide +kernel
  refine rule x y _ nx ny d (a.away ny) ?_
  intro e
  exact nx (pair (by decide : (2 : Fin 4) ≠ 1) (e.trans (a.side y).symm)
    ((c.xy h x y).2.trans (c.xy h 0 y).2.symm)).1

theorem plus (x y : Fin 3) : c.coord h 2 x y = x + y := by
  by_cases nx : x = 0
  · subst x; rw [a.side,zero_add]
  by_cases ny : y = 0
  · subst y; rw [a.base,add_zero]
  by_cases d : x = y
  · subst y
    obtain ⟨u,nu,ne⟩ := (show ∀ x : Fin 3, x ≠ 0 → ∃ u : Fin 3, u ≠ 0 ∧ x ≠ u
      by decide +kernel) x nx
    have rule : ∀ x u t : Fin 3, x ≠ 0 → u ≠ 0 → x ≠ u → t ≠ x → t ≠ x + u → t = x + x := by
      decide +kernel
    refine rule x u _ nx nu ne (a.away nx) ?_
    intro e
    exact ne (pair (by decide : (2 : Fin 4) ≠ 0) (e.trans (a.off nx nu ne).symm)
      ((c.xy h x x).1.trans (c.xy h x u).1.symm)).2
  exact a.off nx ny d

theorem minus (x y : Fin 3) : c.coord h 3 x y = x - y := by
  by_cases ny : y = 0
  · subst y; rw [a.last,sub_zero]
  have rule : ∀ x y t : Fin 3, y ≠ 0 → t ≠ x → t ≠ x + y → t = x - y := by
    decide +kernel
  apply rule x y _ ny
  · intro e
    exact ny (pair (by decide : (3 : Fin 4) ≠ 0) (e.trans (a.last x).symm)
      ((c.xy h x y).1.trans (c.xy h x 0).1.symm)).2
  · intro e
    exact ny (pair (by decide : (3 : Fin 4) ≠ 2) (e.trans (a.last (x+y)).symm)
      ((a.plus x y).trans (a.base (x+y)).symm)).2

end Axes
end Stars15.Grid.Chart
