module

public import Proof.Tickets
@[expose] public section
namespace Thin.Loss
open Fold

variable {r d a k i j l : Int} {p q u v : Dot}

def level (r k : Int) := min k (r-1)
def inked (r d : Int) (p : Dot) := 0≤p.1 ∧ p.1≤r ∧ 1≤p.2 ∧ p.2≤r+d-2

namespace Board
variable (B : Board r d a)

def chosen (p q : Dot) :=
  ink r d a p ∧ Key r (r+d) q ∧ hits (B.mark p) (B.aux q)

theorem move (e : B.chosen p q) : Leg r a p q := B.leg e.1 e.2.1 e.2.2

theorem forced (e : B.chosen p q) (f : B.chosen u q) (v' : p≠u) (g : B.chosen v q) :
    v=p ∨ v=u := by
  have n : B.mark p≠B.mark u := fun z => v' (B.mi e.1 f.1 z)
  have t := e.2.2
  have w := f.2.2
  have s := g.2.2
  unfold hits at t w s
  exact (show B.mark v = B.mark p ∨ B.mark v = B.mark u by omega).imp (B.mi g.1 e.1) (B.mi g.1 f.1)

theorem paired (h : ink r d a p) :
    ∃ q u, q≠u ∧ B.chosen p q ∧ B.chosen p u := by
  obtain ⟨x,hx,zx,w⟩ := B.step h false
  obtain ⟨y,hy,zy,t⟩ := B.step h true
  simp only [signed,Bool.false_eq_true,↓reduceIte] at w t
  exact ⟨x,y,fun e => by rw [e] at w;omega,⟨h,hx,zx,by omega⟩,⟨h,hy,zy,by omega⟩⟩

theorem takes (h : ink r d a p) (f : ∀ w, B.chosen p w → w=q ∨ w=u) :
    B.chosen p q ∧ B.chosen p u := by
  obtain ⟨x,y,n,l,t⟩ := B.paired h
  rcases f x l with rfl|rfl <;> rcases f y t with rfl|rfl <;>
    first | contradiction | exact ⟨l,t⟩ | exact ⟨t,l⟩

include B in
theorem dark (h : inked r d p) : ink r d a p := by
  have := B.hr
  unfold inked at h
  unfold ink outer col
  split <;> omega

theorem top (ex : k=0 ∨ k=r) (y : 0≤l) (z : l<r) (s : l≤k) (t : k≤l+1) :
    l=level r k := by unfold level;omega

theorem pinL (ex : k=0 ∨ k=r) (u : k%2=a) : B.chosen (k,0) (level r k,1) := by
  have := B.hr
  have := B.hd
  have j : col r a (k,0)=0 := by simp [col,u]
  have p : ink r d a (k,0) := by simp only [ink,outer,j];omega
  apply (B.takes (q:=(level r k,0)) p ?_).2
  intro w e
  have l := e.2.1
  have b := B.move e
  simp only [Key,Leg,j] at l b
  have t := top ex l.1 l.2.1 b.1 b.2.1
  rw [Prod.ext_iff,Prod.ext_iff]
  simp only;omega

theorem pinR (ex : k=0 ∨ k=r) (u : (k+(r+d-1))%2≠a) :
    B.chosen (k,r+d-1) (level r k,r+d-1) := by
  have := B.hr
  have := B.hd
  have j : col r a (k,r+d-1)=(r+d-1)+2*r+1 := by simp only [col];split <;> omega
  have p : ink r d a (k,r+d-1) := by simp only [ink,outer,j];omega
  apply (B.takes (u:=(level r k,r+d)) p ?_).1
  intro w e
  have l := e.2.1
  have b := B.move e
  simp only [Key,Leg,j] at l b
  have t := top ex l.1 l.2.1 b.1 b.2.1
  rw [Prod.ext_iff,Prod.ext_iff]
  simp only;omega

theorem travel (e : B.chosen p q) (m : inked r d p) :
    0≤q.1 ∧ q.1<r ∧ q.1≤p.1 ∧ p.1≤q.1+1 ∧
    (q.2=p.2 ∨ q.2=p.2+1 ∨
      (d=2 ∧ p.2=1 ∧ (p.1+1)%2≠a ∧ q.2=2*r+2) ∨
      (d=2 ∧ p.2=r ∧ (p.1+r)%2=a ∧ q.2= -r)) := by
  have := B.hr
  have := B.hd
  have g := e.2.1
  have t := B.move e
  unfold inked at m
  unfold Key at g
  unfold Leg col at t
  split at t <;> omega

end Board
end Thin.Loss
