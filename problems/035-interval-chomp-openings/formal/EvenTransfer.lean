import EvenFirst
namespace EvenBase
open Interval
noncomputable section
variable {a c k d i j r t x y z n : Nat} {P Q : Board}

def freeRow (a d : Nat) := hole (d+1) (a-3)
def triple (a : Nat) (P : Board) :=
  ¬P (a-1) ∧ (P (a-3) ↔ ¬P (a-2))

abbrev fixed (a c k d : Nat) := Frozen a c (Physical.Board a c) (3*a+k) (freeRow a d)

theorem fixed.between (g : Grid a c k d) (f : fixed a c k d P)
    (l : 3*a+k+d<x) (u : x<3*a+k+(a-3)) : P x := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  refine f.2 x (fullAfter g.region (b:=x) (by omega) 0) ?_
  rintro ⟨i,t,e⟩
  unfold freeRow hole at t
  omega

theorem fixed.parity (g : Grid a c k d) (f : fixed a c k d P)
    (l : d≤t) (u : t+1<k) (o : t%2=1) : tail a c t P%2=1 := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  unfold tail
  rw [popfull (by intro z v w; exact fixed.between g f (by omega) (by omega))]
  omega

theorem fixed.last (g : Grid a c k d) (f : fixed a c k d P) :
    (endRange a c k P%2=1 ∧ ¬P (4*a+k-1)) ↔
      triple a (slide (3*a+k) (freeRow a d) P) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  have r (i : Nat) (h : 1≤i) (v : i≤3) :
      slide (3*a+k) (freeRow a d) P (a-i) ↔ P (4*a+k-i) := by
    unfold slide freeRow hole
    rw [show 3*a+k+(a-i)=4*a+k-i by omega]
    exact and_iff_right (by omega)
  rw [triple,r _ (by omega) (by omega),r _ (by omega) (by omega),r _ (by omega) (by omega)]
  unfold endRange
  have e : 4*a+k-1=4*a+k-3+1+1 := by omega
  rw [e,pop,pop,ite_eq_left (by omega),ite_eq_left (by omega),
    popfull (by intro z l h; exact fixed.between g f (by omega) (by omega)),
    show 4*a+k-3+1=4*a+k-2 by omega]
  rcases digit P (4*a+k-3) with ⟨w,v⟩|⟨w,v⟩ <;>
    rcases digit P (4*a+k-2) with ⟨j,u⟩|⟨j,u⟩ <;>
    simp [v,u,w,j] <;> try omega

theorem cover (g : Grid a c k d) (u : ¬freeRow a d i) :
    ∃ t, d≤t ∧ t+1<k ∧ t%2=1 ∧ strip a c t (3*a+k+i) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  unfold freeRow hole at u
  unfold strip
  by_cases h : i≤k
  · exact ⟨d,by omega⟩
  exact ⟨k-3,by omega⟩

theorem projection (g : Grid a c k d) :
    Local a c off (Physical.Board a c) (3*a+k) (freeRow a d) (triple a) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  constructor
  · intro P h
    rw [← fixed.last g h]
    constructor
    · rintro (v|⟨x,l,w⟩)
      · exact False.elim v
      rcases (firstLaw g h.1 l).mp w with z|⟨t,b,u,o,_,e⟩
      · exact z.2
      have := fixed.parity g h b u o
      omega
    intro w
    exact .inr ⟨X a k,by unfold X; omega,(xLaw g h.1).mpr w⟩
  intro P h i hi p
  obtain ⟨t,l,u,o,b⟩ := cover g hi
  refine .inr ⟨2*a+t,by omega,
    (primary g (h.1.cutAt (by omega)) ⟨l,by omega⟩ o).mpr ⟨u,?_⟩⟩
  have v := fixed.parity g h l u o
  have e := popDrop (Q:=cut a c P (3*a+k+i)) b.1 b.2 p
    (by intro z m n; exact and_congr_right fun _ => by unfold strip at b; unfold D; omega)
  unfold tail at *
  omega

theorem earlyDrop (g : Grid a c k d) (x : Nat) :
    Physical.start a c x ↔ ∃ i, x=3*a+k+i ∧ goodAt a c (triple a) (freeRow a d) i := by
  rw [← Physical.equiv g.region.2.1,physicalOpen g.region]
  apply (projection g).hole (by omega) (fullAfter g.region (by omega))
  exact fun w => w.1 (.inr (by omega))

#print axioms projection
#print axioms earlyDrop

end
end EvenBase
