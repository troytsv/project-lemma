import TiltLastLink
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Tilt
open UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



def zig : List (Nat × Nat × Bool) :=
  [(735,1,false),(736,0,true),(736,0,false),(182,1,true),(434,0,false)]

theorem zigBegin (q : Bool) :
    (stride dropD (crown q) 122,(1+space q)%2,q) ∈ zig := by cases q <;> decide +kernel

theorem zigStep {p q b : Bool}
    (h : (x,(y+space q+space p)%2,b) ∈ zig) :
    (stride (crown p) (crown q) x,y%2,(q || (!p && b))) ∈ zig := by
  have ok : (zig.all fun r=>bitList.all fun p=>bitList.all fun q=>
    decide ((stride (crown p) (crown q) r.1,(r.2.1+space q+space p)%2,
      (q || (!p && r.2.2))) ∈ zig))=true := by decide +kernel
  have t:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ h) _ (asBit p)) _ (asBit q)
  rw [show ((y+space q+space p)%2+space q+space p)%2=y%2 by omega] at t
  exact of_decide_eq_true t

theorem zigEnd {p q b : Bool}
    (h : (x,(1+space q+space p)%2,b) ∈ zig) (e : (q || (!p && b))=true) :
    doneAt (crown p) (crown q) (crown false) Profile.right x=1 := by
  have ok : (zig.all fun r=>bitList.all fun p=>bitList.all fun q=>
    if (1+space q+space p)%2=r.2.1 ∧ (q || (!p && r.2.2))=true then
      doneAt (crown p) (crown q) (crown false) Profile.right r.1 == 1 else true)=true := by decide +kernel
  have t:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ h) _ (asBit p)) _ (asBit q)
  simpa only [e,and_self,↓reduceIte,beq_iff_eq] using t

theorem zigRead (n : Nat) {b : Bool} (w : Bright a j P)
    (h : (x,lo a P (3+2*n)%2,b) ∈ zig)
    (g : ∀ i,1≤i → i≤3+2*n → joint a k Q i=crown (Qbit a P i))
    (f : 3+2*n<j → b=true) :
    CrestRead.inside (joint a k Q) Profile.right n x=1 := by
  have hd : ZeroRead.Head a j P := ⟨w.even,w.low,w.mem,w.first⟩
  have e :=w.low
  induction n generalizing x b with
  | zero =>
    have hq : Qbit a P 1=false := offB.mpr (w.first _ (by omega) (by omega))
    rw [CrestRead.inside,g _ (by omega) (by omega),g _ (by omega) (by omega),
      g _ (by omega) (by omega),hq]
    apply zigEnd _ (ZeroRead.stepH (k:=k) hd (by omega : 1≤1) (by omega) f (by omega))
    rw [show 3+2*0=0+1+1+1 by omega,loGrow a k,loGrow a k,loGrow a k,
      show lo a P 0=0 from pop0 (by intro z l r;omega),Nat.zero_add] at h
    change (x,(space (Qbit a P 1)+space (Qbit a P 2)+space (Qbit a P 3))%2,b) ∈ zig at h
    rw [hq] at h;exact h
  | succ n ih =>
    rw [CrestRead.inside,g _ (by omega) (by omega),g _ (by omega) (by omega)]
    rw [show 3+2*(n+1)=3+2*n+1+1 by omega,loGrow a k,loGrow a k] at h
    exact ih (zigStep h) (fun _ l d=>g _ l (by omega)) (ZeroRead.stepH (k:=k) hd (by omega) (by omega) f)
#print axioms zigRead

end Tilt
end
end Screen.DuoPass.FifthHigh

