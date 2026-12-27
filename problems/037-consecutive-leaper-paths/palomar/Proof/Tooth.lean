module

public import Proof.Cross
public import Proof.EvenStrip

@[expose] public section
namespace Thin.Cord.Two
open Fold

def comb (r h : Int) (p : Dot) :=
  hooksTop r p ∨ shaft 0 2 h p ∨ (dots 0 2 r (r+3) (2*r) p ∧ (p.2≠2*r ∨ p.1≤h))
def combKeys (r h : Int) (q : Dot) :=
  ears r q ∨ mesh r 2 r (r+3) (2*r) q ∨
  (1≤q.1 ∧ q.1≤h ∧ q.1<r ∧ (q.2=0 ∨ q.2=2*r+1 ∨ q.2=2*r+2))

def Claw (r h : Int) := Strand r 0 (comb r h) (combKeys r h) (start r) (finish r) (side h r)

variable {r h : Int}

/-- The first insertion on the left makes the whole excursion around
    the odd rectangle. The narrowest even member turns the other way. -/
private def excursion (r : Int) (p : Dot) := lower r p ∨ shaft 0 2 4 p
private def knots (r : Int) (q : Dot) :=
  mesh r 2 r (r+3) (2*r) q ∨ (q.2=0 ∧ 1≤q.1 ∧ q.1≤4 ∧ q.1<r)

private theorem firstExcursion (hr : 4≤r) (he : r%2=0) :
    (r=4 → Chain r 0 (excursion r) (knots r) (3,0) (4,0)) ∧
    (r≥6 → Chain r 0 (excursion r) (knots r) (3,0) (2,0)) := by
  have L := around hr he
  constructor
  · intro f
    have s := (rail r 0 0 0 2 3 (.inl rfl) (by decide)).reverse
    have a := s.bridge L (1,0)
      (by simp [Leg,col]) (by simp only [Leg,col];split <;> omega)
      (by intro p; simp only [shaft,lower,dots,box]; omega)
      (by intro p; simp only [railKnots,mesh,box]; omega)
      (by simp [railKnots]) (by simp only [mesh,box];omega)
    have b := a.bridge (Strand.mark (4,0)) (3,0)
      (by simp only [Leg,col];split <;> omega) (by simp [Leg,col])
      (by rintro ⟨x,y⟩; simp only [cup,shaft,lower,dots,box,spot,Prod.mk.injEq];omega)
      (fun _ _ z => False.elim z)
      (by simp only [cup,spot,Prod.mk.injEq,railKnots,mesh,box];omega) (fun h => h)
    refine b.change ?_ ?_ rfl rfl
    · rintro ⟨x,y⟩;simp only [cup,excursion,shaft,lower,dots,box,same,spot,Prod.mk.injEq];omega
    rintro ⟨x,y⟩;simp only [cup,knots,railKnots,mesh,box,spot,Prod.mk.injEq,noneAt,or_false];omega
  intro f
  have s := rail r 0 0 0 3 4 (.inl rfl) (by decide)
  have a := s.bridge L.reverse (4,0)
    (by simp [Leg,col]) (by simp only [Leg,col];split <;> omega)
    (by intro p; simp only [shaft,lower,dots,box]; omega)
    (by intro p; simp only [railKnots,mesh,box]; omega)
    (by intro h; have := h.2.2;omega) (by simp only [mesh,box];omega)
  have b := a.bridge (Strand.mark (2,0)) (1,0)
    (by simp only [Leg,col];split <;> omega) (by simp [Leg,col])
    (by rintro ⟨x,y⟩; simp only [cup,shaft,lower,dots,box,spot,Prod.mk.injEq];omega)
    (fun _ _ z => False.elim z)
    (by simp only [cup,spot,Prod.mk.injEq,railKnots,mesh,box];omega) (fun h => h)
  refine b.change ?_ ?_ rfl rfl
  · rintro ⟨x,y⟩;simp only [cup,excursion,shaft,lower,dots,box,same,spot,Prod.mk.injEq];omega
  rintro ⟨x,y⟩;simp only [cup,knots,railKnots,mesh,box,spot,Prod.mk.injEq,noneAt,or_false];omega

theorem beginClaw (hr : 4≤r) (he : r%2=0) : Claw r 4 := by
  have e := firstExcursion hr he
  have a : ∃ k i, 1≤k ∧ k<r ∧ k<4 ∧ k≤i ∧ i≤k+1 ∧ i%2=0 ∧ k≤3 ∧ 3≤k+1 ∧
      Chain r 0 (excursion r) (knots r) (3,0) (i,0) := by
    by_cases f : r=4
    · exact ⟨3,4,by decide,by omega,by decide,by decide,by decide,by decide,by decide,by decide,e.1 f⟩
    exact ⟨2,2,by decide,by omega,by decide,by decide,by decide,by decide,by decide,by decide,e.2 (by omega)⟩
  obtain ⟨k,i,b,c,t,f,g,w,x,y,D⟩ := a
  have S := thread (bothTop hr he) D k b c ⟨f,g,w⟩ ⟨x,y,by decide⟩
    (by rintro ⟨u,v⟩;simp only [hooksTop,topLeft,base,box,shaft,Prod.mk.injEq,excursion,lower,dots];omega)
    (by intro p;simp only [ears,outerTop,wall,box,knots,mesh];omega)
    (by simp only [ears,outerTop,wall,box];omega)
    (by simp only [knots,mesh,box];omega)
  apply (S.trim (G:=side 4 r) (by intro p q h;unfold side at h ⊢;omega)).change
  · intro p
    exact or_congr Iff.rfl or_comm
  · rintro ⟨u,v⟩ t
    rcases t with d|d
    · exact .inl d
    right
    simp only [cup,knots,spot,Prod.mk.injEq,mesh,box] at d ⊢;omega
  · rfl
  rfl

end Thin.Cord.Two
