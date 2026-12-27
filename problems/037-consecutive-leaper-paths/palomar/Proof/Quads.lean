module

public import Proof.Packet

@[expose] public section
namespace Thin.Cord.Two
open Fold

/-- After inserting the blocks starting at 4, 8, ... , h-4. The first
    four levels will be added as an end piece, without a crossing. -/
def quilt (r h : Int) (p : Dot) :=
  openCorner r p ∨ (h>4 ∧ h=r+1 ∧ (p=(r,r) ∨ p=(r,0))) ∨
    shaft 0 3 (h-2) p ∨ shaft (r+1) 4 (h-1) p ∨ dots 0 4 (h-1) (r+2) (2*r) p

def cloth (r h : Int) (q : Dot) :=
  cutWall r q ∨ (3≤q.1 ∧ q.1≤h-2 ∧ q.1<r ∧ (q.2=0 ∨ q.2=2*r+1 ∨ q.2=2*r+2)) ∨
   (4≤q.1 ∧ q.1≤h-1 ∧ q.1<r ∧ (q.2=r+2 ∨ 1-r≤q.2 ∧ q.2≤ -1 ∨
    h=r+1 ∧ q.1=r-1 ∧ (q.2= -r ∨ q.2=r+1)))

def Work (r h : Int) :=
  Strand r 0 (quilt r h) (cloth r h) (start r) (.inr (0,1)) (side (h-1) r)

variable {r h : Int}

private theorem startWork (hr : 3≤r) : Work r 4 := by
  have x := (cut hr).trim (G:=side (4-1) r) (by intro p q b;unfold side at b ⊢;omega)
  refine x.change ?_ ?_ rfl rfl
  · rintro ⟨x,y⟩;simp only [quilt,openCorner,base,box,shaft,dots,same,Prod.mk.injEq,Ne];omega
  exact fun _ e => .inl e

private theorem attach_marks (a : 4≤h) (b : h+3≤r) (p : Dot) :
    (cup (quilt r h) (unitMarks r h) p ↔ quilt r (h+4) p) ∧
      ¬(quilt r h p ∧ unitMarks r h p) := by
  constructor
  · have l : shaft 0 3 (h+4-2) p ∨ (h>0 ∧ h+4=r+1 ∧ p=(r,0)) ↔
        shaft 0 3 (h-2) p ∨ p=(h-1,0) ∨ shaft 0 h (lastAt r h) p := by
      rcases p with ⟨i,j⟩
      simp only [shaft,Prod.mk.injEq,lastAt]
      split <;> omega
    have k : shaft (r+1) 4 (h+4-1) p ↔ shaft (r+1) 4 (h-1) p ∨ shaft (r+1) h (h+3) p := by
      simp only [shaft];omega
    have d : dots 0 4 (h+4-1) (r+2) (2*r) p ↔
        dots 0 4 (h-1) (r+2) (2*r) p ∨ dots 0 h (h+3) (r+2) (2*r) p := by
      simp only [dots,box,same];omega
    have g : h+3=r ↔ h+4=r+1 := by omega
    have j := (show h+4>4 by omega)
    have m := (show ¬h=r+1 by omega)
    have w := (show h>0 by omega)
    simp only [w,true_and] at l
    let G := openCorner r p ∨ (h+4=r+1 ∧ p=(r,r)) ∨
       (shaft 0 3 (h+4-2) p ∨ h+4=r+1 ∧ p=(r,0)) ∨
       shaft (r+1) 4 (h+4-1) p ∨ dots 0 4 (h+4-1) (r+2) (2*r) p
    have u : G ↔ quilt r (h+4) p := by
      unfold G quilt
      rw [show h+4>4 ↔ True from iff_true_intro j, true_and, and_or_left]
      simp only [or_assoc,or_comm,or_left_comm]
    apply Iff.trans _ u
    unfold G
    rw [l,k,d,cup,quilt,unitMarks,cup,spot,packet,slab,fed]
    simp only [m,g,false_and,and_false,false_or,or_assoc,or_comm,or_left_comm]
  rcases p with ⟨i,j⟩
  simp only [cup,quilt,unitMarks,spot,Prod.mk.injEq,packet,slab,fed,shaft,dots,box,
    openCorner,base,Ne]
  omega

private theorem attach_keys (a : 4≤h) (b : h+3≤r) :
    Split (cloth r h) (unitKeys r h) := by
  rintro ⟨i,j⟩
  simp only [cloth,cutWall,wall,box,Ne,Prod.mk.injEq,unitKeys,cup,spot,packetKeys,slabKeys]
  omega

private theorem reserve (a : 4≤h) (b : h+3≤r) (p : Dot) :
    cup (cloth r h) (cup (unitKeys r h) (spot (h-1,2*r+2))) p → cloth r (h+4) p := by
  rcases p with ⟨i,j⟩
  intro e
  rcases e with (e|e)|(e|e)
  · exact .inl e
  · right;simp only at e ⊢;omega
  · right;simp only [unitKeys,cup,spot,Prod.mk.injEq,packetKeys,slabKeys] at e ⊢;omega
  right;simp only [spot,Prod.mk.injEq] at e ⊢;omega

private theorem anotherBlock (hr : 3≤r) (odd : r%2=1) (e : h%2=0)
    (a : 4≤h) (b : h+3≤r) (d : Work r h) : Work r (h+4) := by
  have C := thread d (unitRun hr odd e b) (h-1) (Int.le_refl _) (by omega) (by omega) (by omega)
    (fun p f g => (attach_marks a b p).2 ⟨f,g⟩) (attach_keys a b)
    (by simp only [cloth,cutWall,wall,box,Ne,Prod.mk.injEq];omega)
    (by simp only [unitKeys,cup,spot,Prod.mk.injEq,packetKeys,slabKeys];omega)
  exact (C.trim (G:=side (h+4-1) r) (by intro p q f;unfold side at f ⊢;omega)).change
    (fun p => (attach_marks a b p).1) (reserve a b) rfl rfl

theorem make {r h : Int} (hr : 3≤r) (odd : r%2=1) (e : h%4=0)
    (a : 4≤h) (b : h≤r+1) : Work r h := by
  by_cases first : h=4
  · subst h;exact startWork hr
  rw [show h=h-4+4 by omega]
  apply anotherBlock hr odd (by omega) (by omega) (by omega)
  exact make hr odd (by omega) (by omega) (by omega)
termination_by h.toNat
decreasing_by omega

end Thin.Cord.Two
