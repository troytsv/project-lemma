import CrestPassFifthDesk
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000


theorem tilt (s : Params a c r m) (l : 10≤m) (q : joints m u v)
    (d : 3≤j) (l' : j≤4) (h : j≠u) (e : j=3 ∨ u=3) :
    ∃ b, Zig a (r-1) m b (row a c 1 j u (r-1+v)) := by
  have :=s.away;have :=s.length;have :=s.em
  unfold joints at q
  obtain ⟨b,f⟩ : ∃ b, (u≤4 ∧ b=2) ∨ (5≤u ∧ u%2=0 ∧ b=u) ∨
      (5≤u ∧ u%2=1 ∧ b=m) :=
    ⟨if u≤4 then 2 else if u%2=0 then u else m,by repeat' first|omega|split⟩
  refine ⟨b,by omega,by omega,by omega,?_,?_,?_⟩
  · intro t d g o
    rw [entry s (by omega),entry s (by omega)]
    omega
  · intro t d g o
    rw [entry s (by omega),entry s (by omega)]
    omega
  intro t d g o
  rw [entry s (by omega),entry s (by omega)]
  omega

theorem bothX (s : Params a c r m) (l : 10≤m) (q : joints m u v)
    (d : 3≤j) (l' : j≤4) (h : j≠u) :
    XEven a m (row a c 1 j u (r-1+v)) := by
  have :=s.away;have :=s.length;have :=s.em
  unfold joints at q
  let P:=row a c 1 j u (r-1+v)
  have g : pop (fun i=>¬P i) (4*a+3) (4*a+m+1)=2 := by
    refine Current.Wide.Arch.CrestPass.Incline.double
      (i:=4*a+j) (x:=4*a+u) (by omega) (by omega) (by omega)
      (by omega) (by omega) ?_
    intro i l b;unfold P;rw [entry s (by omega)];omega
  have :=complement P (4*a+3) (4*a+m+1)
  change pop P _ _%2=0;omega

theorem tests (s : Params a c r m) (l : 10≤m) (w : 3*m≤r)
    (zero : GuardZero a c (r-1) m) (one : One a c (r-1)) : Tests a c r m := by
  have :=s.length;have :=s.em;have :=s.cm;have :=s.even
  have sz : Size a c (r-1) m:=⟨by omega,by omega,by omega,by omega,by omega⟩
  constructor
  · intro j d t
    refine oneLoss sz s.em l (by omega) one (deck (z:=0) (j:=j) (u:=2) (b:=2) s (by omega) (by omega) (by omega) (by omega)) ?_
    left; rw [entry s (by omega)];omega
  · intro j d
    refine zeroLoss (b:=2) sz s.em l (by omega) zero
      (deck (z:=1) (j:=j) (u:=2) (b:=2) s (by omega) (by omega) (by omega) (by omega)) ?_ ?_
    · refine ⟨rfl,by omega,by omega,by omega,?_,?_⟩ <;> intro t f h e <;>
        rw [entry s (by omega),entry s (by omega)] <;> omega
    unfold XEven
    rw [popfull (by intro i u v;rw [entry s (by omega)];omega)];omega
  · intro u v q j lo hi t p
    have :=q;unfold joints at this
    exact oneLoss sz s.em l (by omega) one
      (deck (z:=0) (j:=j) (u:=u) (b:=r-1+v) s (by omega) lo hi (by omega))
      (deckFlag (u:=u) (v:=v) s l (by omega) (by omega) (by omega) lo hi)
  intro u v q
  have :=q;unfold joints at this
  generalize z : (if u=3 then 4 else 3)=i
  have g : 3≤i ∧ i≤4 ∧ i≠u ∧ (i=3 ∨ u=3) := by split at z <;> omega
  obtain ⟨b,h⟩:=tilt s l q g.1 g.2.1 g.2.2.1 g.2.2.2
  exact zeroLoss sz s.em l (by omega) zero
    (deck (z:=1) (j:=i) (u:=u) (b:=r-1+v) s (by omega) g.1 (by omega) (by omega)) h (bothX s l q g.1 g.2.1 g.2.2.1)

#print axioms tests

end
end Screen.DuoPass.FifthHigh
