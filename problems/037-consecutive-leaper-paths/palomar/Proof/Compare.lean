module

public import Proof.Absolute
public import Proof.AllWide

@[expose] public section

namespace Compare
open Absolute

variable {r n m : ℕ} {x y : Cell r n} {v : Fin m → Cell r n}

theorem dist (i j k : ℕ) : distance i j = k ↔ Thin.Gap i j k := by
  unfold distance Thin.Gap
  omega

theorem step : Adjacent x y ↔ Thin.Leap r x y := by
  simp only [Adjacent,dist,Thin.Leap]

theorem path : Path v ↔ Zebra.IsPath (Thin.Leap r) v := by
  simp only [Path,Zebra.IsPath,step]

theorem cycle : Cycle v ↔ Zebra.IsPath (Thin.Leap r) v ∧ Thin.Closes (Thin.Leap r) v := by
  simp only [Cycle,Thin.Closes,path,step]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩, fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

theorem precise (hr : 3≤r) (hn : 4*r+2≤n) (x y : Cell r n) (k : ℕ)
    (mx : Middle x) (my : Middle y) : Occurs x y k ↔ Position x y k := by
  have e : (if (x.1.val + x.2.val + r) % 2 = 0 then
         2 * (((r + 1) * n + 1) / 2)
       else
         2 * (((r + 1) * n) / 2)) = Thin.portion r n (Thin.tone (r:=r) x) := by
    unfold Thin.portion Thin.tone
    split <;> omega
  simp only [Occurs,Position,dist,e,bound,path]
  exact Thin.wide_positions hr hn x y mx my k

/-- The expected proposition comes from the independent specification,
    including the clipped-subtraction definition of absolute distances. -/
theorem wide : Absolute.Wide := by
  intro r n hr hn
  obtain ⟨⟨⟨f,P⟩,j⟩,⟨⟨g,Q⟩,l⟩,_⟩ := Thin.all_wide hr hn
  refine ⟨⟨⟨f,path.mpr P⟩,?_⟩,⟨⟨g,cycle.mpr Q⟩,?_⟩,precise hr hn⟩
  · exact fun m v h => j m ⟨v,path.mp h⟩
  intro m v h
  exact Nat.le_sub_of_add_le (l m ⟨v,cycle.mp h⟩)

/-- Reversing this jump interchanges 96 and 94. An undirected
    membership test or rounding both to 95 would give wrong answers. -/
theorem reversal :
    Occurs (r:=4) (n:=19) (4,0) (8,5) 96 ∧
    ¬ Occurs (r:=4) (n:=19) (8,5) (4,0) 96 ∧
    Occurs (r:=4) (n:=19) (8,5) (4,0) 94 ∧
    ¬ Occurs (r:=4) (n:=19) (4,0) (8,5) 95 := by
  have H := (wide 4 19 (by decide) (by decide)).2.2
  have h : Middle (r:=4) (n:=19) (4,0) := by unfold Middle; decide
  have g : Middle (r:=4) (n:=19) (8,5) := by unfold Middle; decide
  rw [H _ _ 96 h g,H _ _ 96 g h,H _ _ 94 g h,H _ _ 95 h g]
  unfold Position distance
  decide +kernel

end Compare
