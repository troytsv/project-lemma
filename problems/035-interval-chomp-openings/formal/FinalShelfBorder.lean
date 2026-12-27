import FinalShelfRed
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


theorem blackStart (h : Bool) :
    (openAt (lost false) (black false) (black h) 6,space h) ∈ blackList := by
  cases h <;> decide +kernel

theorem blackTrace (n : Nat)
    (u : joint a k P (3+2*n+3)=lost false)
    (g : ∀ i, 3≤i → i≤3+2*n+2 → joint a k P i=black (Hbit a k P i))
    (one : joint a k P 1=black false) (two : joint a k P 2=⟨false,false,false,true⟩)
    (h : ¬P (3*a+k+(3+2*n+2))) (e : hi a k P (3+2*n+3)%2=0) :
    CrestRead.inside (joint a k P) Profile.noQ n (header n (joint a k P) 6)=1 := by
  have d : Hbit a k P (3+2*n+2)=false := offB.mpr h
  let y := Hbit a k P (3+2*n+1)
  rw [show 3+2*n+3=3+2*n+1+1+1 by omega,hiGrow,hiGrow,hiGrow,
    show 3+2*n+1+1+1=3+2*n+3 by omega,show 3+2*n+1+1=3+2*n+2 by omega,u,
    g (3+2*n+2) (by omega) (by omega),d] at e
  change (hi a k P (3+2*n)+space y+1+1)%2=0 at e
  have b : space y≤1 := by unfold space;cases y <;> decide
  have t := blackStart y
  rw [show space y=hi a k P (3+2*n)%2 by omega] at t
  rw [header,u,g _ (by omega) (by omega),d,g _ (by omega) (by omega)]
  exact blackRun n t (fun i l r => g i l (by omega)) one two

def Edge (a k m : Nat) (P : Board) (u v w : Slot) :=
  ∀ i, m<i → i≤k → Profile.slot a P i=(if i=k then u else if i=m+1 then w else v)

theorem border (r : Nat) {s d : Nat} {u v w : Slot} {F : Nat → Slot}
    (l : m+3≤k) (e : m+(1+2*r)=k)
    (h : ∀ i, m<i → i≤k → F i=(if i=k then u else if i=m+1 then w else v))
    (first : shrink u v 3=s) (next : shrink v v s=s) (end' : beginAt w s=d) :
    CrestRead.outside m F r 3=d := by
  cases r with
  | zero => omega
  | succ r =>
    rw [CrestRead.outside,h _ (by omega) (by omega),h _ (by omega) (by omega),
      ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),first]
    have c (i : Nat) (b : i≤r) : CrestRead.outside m F i s=d := by
      induction i with
      | zero =>
        rw [CrestRead.outside,h _ (by omega) (by omega),ite_eq_right (by omega),ite_eq_left rfl,end']
      | succ j ih =>
        rw [CrestRead.outside,h _ (by omega) (by omega),h _ (by omega) (by omega),
          ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
          ite_eq_right (by omega),next]
        exact ih (by omega)
    exact c r (by omega)

theorem transfer (s : Bounds a c k m) (f : Ready a c P) (cap : ∀ z, P z → z<4*a)
    {z : Tip} (p : Profile.tip a P=z) {u v w : Slot} (b : Edge a k m P u v w)
    {s' d : Nat} (first : shrink u v 3=s') (next : shrink v v s'=s') (end' : beginAt w s'=d)
    (e : 3+2*n+3=m) :
    Loss a c off P ↔ CrestRead.inside (joint a k P) z n (header n (joint a k P) d)=1 := by
  have :=s.e;have :=s.odd;have :=s.w;have :=s.l
  obtain ⟨r,v⟩ : ∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  rw [←lowerBoard s.toSize (CrestWord.certify v e) f (fun z p => Nat.le_of_lt (cap z p)),
    calculate,p,border r (by omega) v b first next end']

#print axioms transfer

end UpperShelf
end
end Screen.DuoPass.FifthHigh
