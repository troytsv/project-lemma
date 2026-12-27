import HStripW
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def Xn (P : Board) (t : Nat) := pop P 0 t
def Wn (a : Nat) (P : Board) (l t : Nat) := pop P (a+l) (a+t)
def J (a : Nat) (P : Board) := bit P (a-1)

def pathTest (a m : Nat) (P : Board) (t : Nat) :=
  (1≤t ∧ t<m ∧ Wn a P 0 t%2=0 ∧ Xn P t%2=(t+J a P)%2) ∨
  (t=m ∧ Wn a P 0 m%2=0 ∧ Xn P m%2=0) ∨
  (t=m+1 ∧ Wn a P 1 (m+1)%2=0 ∧ Xn P m%2=1)
def clue (a m : Nat) (P : Board) := ∃ t, pathTest a m P t

abbrev trim (a d m s : Nat) (P : Board) := slide (2*a+s) (line a d m) P

theorem xPop (_g : FieldG a c r d m s) (h : t≤m) :
    cs a P s (s+t)=Xn (trim a d m s P) t := by
  unfold cs C Xn
  rw [←offsetPop,show 2*a+(s+t)=2*a+s+t by omega,
    show pop P (2*a+s) (2*a+s+t) = pop P (2*a+s+0) (2*a+s+t) by rfl,
    offsetPop]
  apply popEq
  intro y _ u; exact (and_iff_right (show line a d m y from .inl (by omega))).symm

theorem wPop (_g : FieldG a c r d m s) (l t : Nat) :
    ds a P (s+l) (s+t)=Wn a (trim a d m s P) l t := by
  unfold ds E3 Wn
  rw [←offsetPop,show 3*a+(s+l)=2*a+s+(a+l) by omega,
    show 3*a+(s+t)=2*a+s+(a+t) by omega,offsetPop]
  apply popEq
  intro y v _
  exact (and_iff_right (show line a d m y from .inr (.inr (by omega)))).symm

theorem jPop (g : FieldG a c r d m s) :
    bit (E3 a P) (s-1)=J a (trim a d m s P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have e : trim a d m s P (a-1) ↔ E3 a P (s-1) := by
    unfold trim slide E3
    rw [and_iff_right (show line a d m (a-1) from .inr (.inr (by omega))),
      show 2*a+s+(a-1)=3*a+(s-1) by omega]
  unfold J
  by_cases w : E3 a P (s-1)
  · rw [bit1 w,bit1 (e.mpr w)]
  rw [bit0 w,bit0 (mt e.mp w)]

theorem prevW (g : FieldG a c r d m s) (f : Held a c d m s P) (l : 0<t) (u : t<m) :
    ds a P (s+t-m) s = (m-t-1)+J a (trim a d m s P) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold ds
  rw [Gap.add _ (j:=s-1) (by omega) (by omega),
    popfull (fun j e h=>f.earlyW g _ (by omega) h),
    show s-1-(s+t-m)=m-t-1 by omega,←jPop g]
  congr 1
  generalize E3 a P=Q
  have e (x : Nat) : pop Q x (x+1)=bit Q x := by
    rw [pop,pop0 (l:=x) (r:=x) (by intro; omega),ite_eq_left (Nat.le_refl _),Nat.zero_add]
  have v := e (s-1)
  rw [show s-1+1=s by omega] at v; exact v

end
end EvenH
