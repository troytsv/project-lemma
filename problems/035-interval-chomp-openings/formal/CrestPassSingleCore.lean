import CrestPassLakeLine
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Single
variable {j n t z : Nat} {f : Nat → Joint} {w : Bool} {F : Nat → Nat}

def orbit (w : Bool) : List (Nat × Nat) :=
  if w then [(691,1),(206,1),(176,1),(174,1),(692,0),(179,1),(178,0),(175,0)]
  else [(178,1),(177,1),(176,0),(691,0),(692,1)]

def stamp (x : Bool) : Joint := ⟨true,true,x,true⟩
def low (w : Bool) : Joint := if w then behindH else solid
def start (w : Bool) : Nat := if w then 7 else 16

theorem hop (u v : Bool) (e : (z,(n+space v+space u)%2)∈orbit w) :
    (stride (stamp u) (stamp v) z,n%2)∈orbit w := by
  have q : ((orbit w).all fun p=>
    decide ((stride (stamp u) (stamp v) p.1,(p.2+space u+space v)%2)∈orbit w))=true := by
    cases w <;> cases u <;> cases v <;> decide +kernel
  rw [List.all_eq_true] at q
  specialize q _ e
  rw [decide_eq_true_eq] at q
  rwa [show ((n+space v+space u)%2+space u+space v)%2=n%2 by omega] at q

theorem endAt (x : Bool) (e : (z,space x%2)∈orbit w) :
    doneAt (stamp x) (low w) behindH ⟨true,true,true⟩ z=1 := by
  have q : ((orbit w).all fun p=>
    if p.2=space x%2 then doneAt (stamp x) (low w) behindH ⟨true,true,true⟩ p.1 == 1 else true)=true := by
    cases w <;> cases x <;> decide +kernel
  rw [List.all_eq_true] at q
  specialize q _ e
  simpa using q

theorem runIn {L : Nat → Bool} (n : Nat) (u : f 1=behindH) (v : f 2=low w)
    (line : ∀ j, 3≤j → j≤3+2*n → f j=stamp (L j)) (base : F 2=0)
    (step : ∀ j, 2≤j → j<3+2*n → F (j+1)=F j+space (L (j+1)))
    (e : (z,F (3+2*n)%2) ∈ orbit w) :
    CrestRead.inside f ⟨true,true,true⟩ n z=1 := by
  induction n generalizing z with
  | zero =>
    rw [CrestRead.inside,line _ (by omega) (by omega),u,v]
    exact endAt _ (by simpa [step 2 (by omega) (by omega),base] using e)
  | succ n ih =>
    rw [CrestRead.inside,line _ (by omega) (by omega),line _ (by omega) (by omega)]
    rw [show 3+2*(n+1)=3+2*n+1+1 by omega,step _ (by omega) (by omega),step _ (by omega) (by omega)] at e
    exact ih (fun j l u=>line _ l (by omega)) (fun j l u=>step _ l (by omega)) (hop _ _ e)

theorem lineIn {L : Nat → Bool} (n : Nat) (u : f 1=behindH) (v : f 2=low w)
    (line : ∀ j, 3≤j → j≤3+2*n+3 → f j=stamp (L j)) (base : F 2=0)
    (step : ∀ j, 2≤j → j<3+2*n+3 → F (j+1)=F j+space (L (j+1)))
    (e : F (3+2*n+3)%2=0) (last : L (3+2*n+3)=false)
    (prev : w=true ∨ L (3+2*n+2)=true) :
    CrestRead.inside f ⟨true,true,true⟩ n (header n f (start w))=1 := by
  refine runIn n u v (fun j l u=>line _ l (by omega)) base (fun j l u=>step _ l (by omega)) ?_
  rw [header,line _ (by omega) (by omega),line _ (by omega) (by omega),
    line _ (by omega) (by omega),last]
  rw [show 3+2*n+3=3+2*n+2+1 by omega,step _ (by omega) (by omega),
    show 3+2*n+2=3+2*n+1+1 by omega,step _ (by omega) (by omega),
    step _ (by omega) (by omega)] at e
  change (F (3+2*n)+space (L (3+2*n+1))+space (L (3+2*n+2))+space (L (3+2*n+3)))%2=0 at e
  rw [last] at e
  generalize L (3+2*n+2)=p at prev e ⊢
  generalize L (3+2*n+1)=q at e ⊢
  rw [show F (3+2*n)%2=(1+space q+space p)%2 by change (_+_+_+1)%2=0 at e;omega]
  cases w <;> cases p <;> cases q <;> first | decide +kernel | simp at prev

#print axioms lineIn

end Single

end
end Screen.DuoPass.FifthHigh
