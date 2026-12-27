import GCZoneLow
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def lead (m : Nat) (P : Board) (t : Nat) := pop P 0 (min t (m-2)) + (t-(m-2))
def swath (a m : Nat) (P : Board) (t : Nat) := pop P (a+t-m) (a+t)
def deep (a m : Nat) (P : Board) (t : Nat) := lead m P t%2=1 ∧ swath a m P t%2=0
def shallow (a m : Nat) (P : Board) (t : Nat) :=
  lead m P t%2=(t+J a P)%2 ∧ Wn a P 0 t%2=0
def wake (a d m : Nat) : Mark := fun P =>
  ∃ t, 1≤t ∧ t<m ∧ (if d=2*m then shallow a m P t else deep a m P t)

abbrev shore (a d m : Nat) (P : Board) := slide (2*a+d) (coast a d m) P

theorem Seal.head (g : F a c r d m s) (f : Seal a c d m P) (u : t<m) :
    cs a P d (d+t)=lead m (shore a d m P) t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold cs lead
  rw [Gap.add _ (j:=d+min t (m-2)) (by omega) (by omega),popfull (l:=d+min t (m-2))
    (r:=d+t) (fun j l u=>f.mid g j (by omega) (by omega)),show d+t-(d+min t (m-2))=t-(m-2) by omega]
  congr 1
  unfold C
  rw [←offsetPop,show 2*a+(d+min t (m-2))=2*a+d+min t (m-2) by omega,
    show pop P (2*a+d) (2*a+d+min t (m-2)) = pop P (2*a+d+0) (2*a+d+min t (m-2)) by rfl,
    offsetPop]
  apply popEq
  intro y _ h; exact (and_iff_right (show coast a d m y from .inl (by omega))).symm

theorem dFree (g : F a c r d m s) (e : d≠2*m) (h : 1≤t) :
    ds a P (d+t-m) (d+t)=swath a m (shore a d m P) t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold ds E3 swath
  rw [←offsetPop,show 3*a+(d+t-m)=2*a+d+(a+t-m) by omega,
    show 3*a+(d+t)=2*a+d+(a+t) by omega,offsetPop]
  apply popEq
  intro y v _
  exact (and_iff_right (show coast a d m y from .inr ⟨by omega,.inl e⟩)).symm

theorem dHigh (g : F a c r d m s) :
    ds a P (d+0) (d+t)=Wn a (shore a d m P) 0 t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold ds E3 Wn
  rw [←offsetPop,show 3*a+(d+0)=2*a+d+(a+0) by omega,
    show 3*a+(d+t)=2*a+d+(a+t) by omega,offsetPop]
  apply popEq
  intro y v _
  exact (and_iff_right (show coast a d m y from .inr ⟨by omega,.inr (.inr (by omega))⟩)).symm
end
end EvenG
