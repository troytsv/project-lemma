module

public import Proof.RightPair

@[expose] public section
namespace Thin.Cord.Two
open Fold

/-- The last block uses the last rail mark as well. -/
def lastAt (r h : Int) := if h+3=r then h+3 else h+2
def packet (r h : Int) (p : Dot) := slab r h p ∨ shaft 0 h (lastAt r h) p
def packetKeys (r h : Int) (q : Dot) :=
  slabKeys r h q ∨ (h≤q.1 ∧ q.1≤h+2 ∧ (q.2=0 ∨ q.2=2*r+1))

variable {r h : Int}

theorem pack (hr : 3≤r) (odd : r%2=1) (e : h%2=0) (b : h+3≤r) :
    Chain r 0 (packet r h) (packetKeys r h) (h,2*r) (h,0) := by
  let c : Int := if h+3=r then 2*r+1 else 0
  have k := rail r 0 0 0 h (lastAt r h) (.inl rfl) (by unfold lastAt;split <;> omega)
  have D := (paired hr odd b e).bridge k.reverse (h+2,c)
    (by simp only [c,Leg,col];split <;> split <;> omega)
    (by simp only [c,lastAt,Leg,col];split <;> split <;> omega)
    (by rintro ⟨u,v⟩;simp only [slab,fed,shaft,dots,box,Prod.mk.injEq];omega)
    (by intro p;simp only [slabKeys,railKnots];omega)
    (by simp only [slabKeys,c];split <;> omega)
    (by simp only [c,lastAt,railKnots];split <;> omega)
  refine D.change (fun _ => Iff.rfl) ?_ rfl rfl
  rintro ⟨x,y⟩ ((d|d)|d)
  · exact .inl d
  · right; simp only [spot,Prod.mk.injEq,c] at d;split at d <;> simp only <;> omega
  right; simp only [railKnots,lastAt] at d;split at d <;> simp only <;> omega

def unitMarks (r h : Int) := cup (spot (h-1,0)) (packet r h)
def unitKeys (r h : Int) := cup (spot (h-1,2*r+1)) (packetKeys r h)

theorem unitRun (hr : 3≤r) (odd : r%2=1) (e : h%2=0) (b : h+3≤r) :
    Chain r 0 (unitMarks r h) (unitKeys r h) (h-1,0) (h,0) := by
  have D := (Strand.mark (h-1,0)).bridge (pack hr odd e b) (h-1,2*r+1)
    (by simp only [Leg,col];split <;> omega) (by simp only [Leg,col];split <;> omega)
    (by rintro ⟨u,v⟩;simp only [spot,Prod.mk.injEq,packet,slab,fed,shaft,dots,box];omega)
    (fun _ f => False.elim f) (fun f => f) (by simp only [packetKeys,slabKeys];omega)
  refine D.change (fun _ => Iff.rfl) ?_ rfl rfl
  exact fun _ f => f.imp (fun g => g.elim False.elim id) id

end Thin.Cord.Two
