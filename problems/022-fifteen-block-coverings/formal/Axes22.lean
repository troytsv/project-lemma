import Projection22
open Finset
namespace Stars15.Grid.Chart
open Inverse
variable {z : Model} (c : Chart z) (h : Frame z)
noncomputable section

/-- Numbering the labels within a class is independent of which labels it contains. -/
def rename (f : Fin 4 → Equiv.Perm (Fin 3)) : Chart z where
  cls := c.cls
  name i := (f i).trans (c.name i)
  idx i p := (f i).symm (c.idx i p)
  hit i p := by simp only [Equiv.trans_apply,Equiv.apply_symm_apply]; exact c.hit i p

def horizontal (i : Fin 4) (ne : i ≠ 1) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun x => c.idx i (c.atXY h (x,0))) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,rfl⟩
    intro x y eq
    have he : c.atXY h (x,0) = c.atXY h (y,0) := (c.projection h ne).1
      (Prod.ext eq ((c.xy h x 0).2.trans (c.xy h y 0).2.symm))
    exact (Prod.mk.inj ((c.atXY h).injective he)).1)

def vertical : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun y => c.idx 2 (c.atXY h (0,y))) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,rfl⟩
    intro x y eq
    have he : c.atXY h (0,x) = c.atXY h (0,y) :=
      (c.projection h (by decide : (2 : Fin 4) ≠ 0)).1
        (Prod.ext eq ((c.xy h 0 x).1.trans (c.xy h 0 y).1.symm))
    exact (Prod.mk.inj ((c.atXY h).injective he)).2)

def coord (i : Fin 4) (x y : Fin 3) := c.idx i (c.atXY h (x,y))

structure Axes : Prop where
  base : ∀ x, c.coord h 2 x 0 = x
  side : ∀ y, c.coord h 2 0 y = y
  last : ∀ x, c.coord h 3 x 0 = x

theorem orient : ∃ d : Chart z, d.Axes h := by
  let c := chart h
  let a := c.horizontal h 2 (by decide)
  let b := a.trans (c.vertical h).symm
  let d := c.horizontal h 3 (by decide)
  let t := c.rename ![Equiv.refl _, b, a, d]
  have b0 : b 0 = 0 := (c.vertical h).symm_apply_apply 0
  have align (x y) : t.atXY h (x,y) = c.atXY h (x,b y) := by
    apply (t.projection h (by decide : (0 : Fin 4) ≠ 1)).1
    apply Prod.ext
    · change t.idx 0 _ = c.idx 0 _
      exact (t.xy h x y).1.trans (c.xy h x (b y)).1.symm
    · change t.idx 1 _ = b.symm (c.idx 1 _)
      rw [(t.xy h x y).2,(c.xy h x (b y)).2,Equiv.symm_apply_apply]
  refine ⟨t,fun x => ?_,fun y => ?_,fun x => ?_⟩
  · rw [coord,align,b0]
    exact a.symm_apply_apply x
  · rw [coord,align]
    change a.symm (c.vertical h ((c.vertical h).symm (a y))) = y
    rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  · rw [coord,align,b0]
    exact d.symm_apply_apply x

end
end Stars15.Grid.Chart
