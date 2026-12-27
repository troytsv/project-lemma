module

public import Proof.Quads

@[expose] public section
namespace Thin.Cord.Two
open Fold

variable {r : Int}

private def front (r : Int) (p : Dot) :=
  (p.2=0 ∧ p.1≤2) ∨ (r+1≤p.2 ∧ p.1≤3) ∨ (r=3 ∧ p.1=r ∧ (p.2=0 ∨ p.2=r))

private theorem front_mark (hr : 3≤r) (p : Dot) :
    packet r 0 p ↔ Gnd r (r+2) 0 p ∧ front r p := by
  rcases p with ⟨i,j⟩
  simp only [packet,slab,fed,shaft,dots,box,same,Prod.mk.injEq,lastAt,Gnd,front]
  split <;> omega

private theorem back_mark (hr : 3≤r) (p : Dot) :
    quilt r (r+1) p ↔ Gnd r (r+2) 0 p ∧ ¬front r p := by
  rcases p with ⟨i,j⟩
  by_cases e : r=3
  · simp only [quilt,openCorner,base,box,shaft,dots,same,Prod.mk.injEq,Ne,Gnd,front]
    omega
  have z : ¬(r=3) := e
  have f : r+1>4 := by omega
  simp only [quilt,openCorner,base,box,shaft,dots,same,Prod.mk.injEq,Ne,Gnd,front,
    z,f,false_and,or_false,true_and]
  omega

theorem oddThree (hr : 3≤r) (e : r%4=3) :
    Chain r 0 (Gnd r (r+2) 0) (Key r (r+2)) (0,r) (0,2*r) := by
  have A := (make (h:=r+1) hr (by omega) (by omega) (by omega) (by omega)).clear
  have B := (pack (h:=0) hr (by omega) (by decide) (by omega)).reverse
  have C := A.glue B (shortLeg (by decide) (by decide) (.inr rfl))
    (fun p h b => ((back_mark hr p).mp h).2 ((front_mark hr p).mp b).2)
    (by rintro ⟨i,j⟩;simp only [cloth,cutWall,wall,box,Ne,Prod.mk.injEq,packetKeys,slabKeys];omega)
  refine C.change ?_ ?_ rfl rfl
  · intro p
    rw [cup,back_mark hr,front_mark hr]
    by_cases z : front r p <;> simp [z]
  rintro ⟨i,j⟩; simp only [cup,cloth,cutWall,wall,box,Ne,Prod.mk.injEq,packetKeys,slabKeys,Key];omega

end Thin.Cord.Two
