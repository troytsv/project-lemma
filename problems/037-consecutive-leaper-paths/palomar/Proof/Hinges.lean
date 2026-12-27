/- A boundary column of the diamond supplies forced links. Every insertion
   below replaces a single step. This also works when an end mark is used. -/
module

public import Proof.DiamondLine
public import Proof.Ribbon
public import Proof.Rail

@[expose] public section
namespace Thin.Cord.Two
open Fold ThinWrap Peel Loss

def base (r : Int) := box 0 r 1 r
def wall (r : Int) := box 0 (r-1) 1 (r+1)

def side (l h : Int) (p q : Dot) :=
  p.2=1 ∧ q.2=1 ∧ l≤q.1 ∧ q.1<h ∧ q.1≤p.1 ∧ p.1≤q.1+1 ∧ p.1%2=0

def both (r : Int) (p q : Dot) :=
  side 0 r p q ∨ (p=(0,r) ∧ q=(0,r+1))

abbrev start (r : Int) : Place := .inl (0,r)
abbrev finish (r : Int) : Place := .inr (r-1,r+1)

def openCorner (r : Int) (p : Dot) := base r p ∧ p≠(r,r)
def cutWall (r : Int) (q : Dot) := wall r q ∧ q≠(r-1,r+1)

variable {r l h : Int} {p q : Dot} {A M E N K : Zone} {x y : Place}

private def field (r : Int) (p : Dot) :=
  0 ≤ p.1 ∧ p.1 ≤ 2*r ∧ 0 ≤ p.2 ∧ p.2 ≤ 2*r ∧ (p.1+p.2)%2=1

private theorem west (g : side l h p q) {s t : Dot} (a : A (Vsite q))
    (b : Vsite q≠s) (c : Vsite q≠t) (u : ∀ v, A v → 0≤v.2) : lock A s t p q := by
  refine ⟨a,b,c,(4*q.1+2-2*p.1,1),?_⟩
  rintro ⟨i,j⟩ v d
  have m := u _ v
  unfold side at g
  simp only [diag,Vsite,H,Prod.mk.injEq] at d m ⊢
  omega

/-- Reflected full square. Keep the upper right and every left hinge. -/
theorem full (hr : 3≤r) :
    Strand r 0 (base r) (wall r) (start r) (finish r) (both r) := by
  have S : Rope (field r) (0,2*r-1) (2*r-1,2*r) := by
    have t : Rope (field r) (0,2*r-1) (2*r-1,2*r-0) := by
      refine (sFull r (by omega)).transform (fun p => (p.1,2*r-p.2)) (fun p => (p.1,2*r-p.2)) ?_ ?_ ?_ ?_
      · intro p;apply Prod.ext <;> dsimp only <;> first | rfl | omega
      · intro p;apply Prod.ext <;> dsimp only <;> first | rfl | omega
      · intro p;simp only [field];omega
      intro p q g;simp only [diag] at g ⊢;omega
    simpa using t
  have d := diamondLine r 0 S (fun _ b => b.2.2.2.2)
  have e := d.trim (G:=both r) (by
    rintro p q (g|⟨rfl,rfl⟩)
    · refine west g ?_ ?_ ?_ (fun _ h => h.2.2.1) <;>
        simp only [field,Ne,Vsite,Prod.ext_iff] <;> unfold side at g <;> omega
    refine ⟨?_,?_,?_,(2,2*r-1),?_⟩
    · simp only [field,Vsite];omega
    · simp only [Ne,Vsite,Prod.mk.injEq];omega
    · simp only [Ne,Vsite,Prod.mk.injEq];omega
    rintro ⟨i,j⟩ f g
    simp only [field,Vsite,H,diag,Prod.mk.injEq] at f g ⊢;omega)
  refine e.change ?_ ?_ ?_ ?_
  · intro p;simp only [base,box,field,H];omega
  · intro p;simp only [wall,box,field,Vsite];omega
  · exact inkH (0,r)
  rw [show (2*r-1,2*r) = Vsite (r-1,r+1) by simp only [Vsite,Prod.mk.injEq];omega]
  exact inkV _

/-- Transpose after clipping out the southeast pair. -/
theorem cut (hr : 3≤r) :
    Strand r 0 (openCorner r) (cutWall r) (start r) (.inr (0,1)) (side 1 r) := by
  let P := fun x => field r x ∧ x.1+x.2 < 4*r-1
  have S : Rope P (1,0) (0,2*r-1) := by
    refine (sTrim r hr).transform Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · intro p;simp only [P,field,Prod.fst_swap,Prod.snd_swap];omega
    intro p q g;exact And.symm g
  have d := diamondLine r 0 S.reverse (fun _ b => b.1.2.2.2.2)
  have e := d.trim (G:=side 1 r) (by
    intro p q g
    refine west g ?_ ?_ ?_ (fun _ h => h.1.2.2.1)
    all_goals simp only [P,field,Ne,Vsite,Prod.ext_iff];unfold side at g;omega)
  refine e.change ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩;simp only [openCorner,base,box,P,field,H,Ne,Prod.mk.injEq];omega
  · rintro ⟨i,j⟩;simp only [cutWall,wall,box,P,field,Vsite,Ne,Prod.mk.injEq];omega
  · exact inkH (0,r)
  exact inkV (0,1)

end Thin.Cord.Two
