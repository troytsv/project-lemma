import IMenu
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def readout (a : Nat) (P : Board) (t : Nat) :=
  (t+pop P (a-3) (a-1))%2=1 ∧
  pop P a (a+t)%2=0 ∧ pop P 0 t%2=bit P (a-1)

theorem reveal (g : Zone a c r d m s) (P : Board) (h : t+4≤c) :
    clue a s P t ↔ readout a (slide (2*a+s) (hole s (a-3)) P) t := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  let Q := slide (2*a+s) (hole s (a-3)) P
  have e (i) (v : i<s ∨ a-3≤i) : Q i ↔ P (2*a+s+i) := and_iff_right v
  have k (l u : Nat) (v : a-3≤l) :
      pop Q l u=ds a P (s+l-a) (s+u-a) := by
    unfold ds E3; rw [←offsetPop]
    by_cases j : l≤u
    · rw [show 3*a+(s+l-a)=2*a+s+l by omega,show 3*a+(s+u-a)=2*a+s+u by omega,
          offsetPop]
      exact popEq (fun i w _=>e _ (.inr (by omega)))
    rw [pop0 (by intro; omega),pop0 (by intro; omega)]
  have y : pop Q 0 t=cs a P s (s+t) := by
    unfold cs C; rw [←offsetPop,show 2*a+(s+t)=2*a+s+t by omega]
    have b := offsetPop P (2*a+s) 0 t
    exact (popEq (fun i _ w=>e _ (.inl (by omega)))).trans b.symm
  have w : bit Q (a-1)=bit P (3*a+(s-1)) := by
    have u := e (a-1) (.inr (by omega))
    rw [show 2*a+s+(a-1)=3*a+(s-1) by omega] at u
    by_cases j : Q (a-1)
    · rw [bit1 j,bit1 (u.mp j)]
    rw [bit0 j,bit0 (mt u.mpr j)]
  unfold readout
  rw [k _ _ (by omega),k _ _ (by omega),y,w,
    show s+(a-3)-a=s-3 by omega,show s+(a-1)-a=s-1 by omega,show s+a-a=s by omega,
    show s+(a+t)-a=s+t by omega,clue]

end
end Isle
