import CoastPassStrand
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Ledge
open Narrow Strand

def early (z p : Bool) : List Nat :=
  if z then if p then [178,177,731,692] else [179,176,690,691]
  else if p then [196,216,199,198] else [194,773,197]
def late (z : Bool) : List Nat := if z then [177,692] else [196,198,216]

theorem enter (z u v:Bool) (t:Nat) (h:t ∈ late z) :
    stride (chip u) (chip u) t ∈ late z ∧ stride solid (chip v) t ∈ early z v := by
  have a : (late z).all (fun j=>decide (stride (chip u) (chip u) j ∈ late z ∧
    stride solid (chip v) j ∈ early z v))=true:=by
    cases z <;> cases u <;> cases v <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp a _ h)

theorem step (z u v:Bool) (t:Nat) (h:t ∈ early z u) :
    stride (chip u) (chip v) t ∈ early z v := by
  have a : (early z u).all (fun j=>decide (stride (chip u) (chip v) j ∈ early z v))=true:=by
    cases z <;> cases u <;> cases v <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp a _ h)

theorem exit (z u:Bool) (t:Nat) :
    (t ∈ late z → doneAt solid behindH behindH ⟨true,true,z⟩ t=1) ∧
    (t ∈ early z u → doneAt (chip u) behindH behindH ⟨true,true,z⟩ t=1) := by
  constructor
  · intro h
    have a:(late z).all (fun j=>doneAt solid behindH behindH ⟨true,true,z⟩ j==1) = true := by
      cases z <;> decide +kernel
    exact eq_of_beq (List.all_eq_true.mp a _ h)
  intro h
  have a:(early z u).all (fun j=>doneAt (chip u) behindH behindH ⟨true,true,z⟩ j==1) = true := by
    cases z <;> cases u <;> decide +kernel
  exact eq_of_beq (List.all_eq_true.mp a _ h)

def start (i j:Nat) := (j<i ∧ j%2=1) ∨ (i<j ∧ j%2=0)

theorem left (f : Nat→Joint) (b : Nat→Bool) (z:Bool)
    (l:3≤i) (e:i%2=1) (pin:b i=true)
    (q₁:f 1=behindH) (q₂:f 2=behindH) (r t:Nat)
    (shape:∀ j,3≤j → j≤3+2*r → f j=chip (b j))
    (pair:∀ j,3≤j → j<3+2*r → start i j → b j=b (j+1))
    (phase:t ∈ if i≤3+2*r then late z else early z (b (3+2*r))) :
    inside f ⟨true,true,z⟩ r t=1 := by
  induction r generalizing t with
  | zero =>
    rw [inside,q₁,q₂,shape _ (by omega) (by omega)]
    split at phase
    · rw [show 3=i by omega,pin];exact (exit z true t).1 phase
    exact (exit _ _ _).2 phase
  | succ r ih =>
    let j:=3+2*r
    have j0 : j=3+2*r:=rfl
    rw [inside,shape _ (by omega) (by omega),shape _ (by omega) (by omega)]
    apply ih _ (fun b l u=>shape _ l (by omega)) (fun b l u=>pair _ l (by omega))
    change t ∈ if i≤j+2 then late z else early z (b (j+2)) at phase
    change stride (chip (b (j+2))) (chip (b (j+1))) t ∈ if i≤j then late z else early z (b j)
    split
    · rw [ite_eq_left (show i≤j+2 by omega)] at phase
      rw [←pair (j+1) (by omega) (by omega) (.inr (by omega))]
      exact (enter _ _ false _ phase).1
    split at phase
    · rw [show j+2=i by omega,pin,←pair j (by omega) (by omega) (.inl (by omega))]
      exact (enter _ false _ _ phase).2
    rw [←pair j (by omega) (by omega) (.inl (by omega))]
    exact step _ _ _ _ phase

def jump (p:Bool):List Nat := if p then [176,179] else [178]

theorem tip (f : Nat→Joint) (b : Nat→Bool) (q₁:f 1=behindH) (q₂:f 2=solid) (r t:Nat)
    (shape:∀ j,3≤j → j≤3+2*r → f j=chip (b j))
    (pair:∀ j,3≤j → j<3+2*r → j%2=1 → b j=b (j+1))
    (phase:t ∈ jump (b (3+2*r))) :
    inside f ⟨true,true,true⟩ r t=1 := by
  induction r generalizing t with
  | zero =>
    rw [inside,q₁,q₂,shape _ (by omega) (by omega)]
    change t ∈ jump (b 3) at phase
    have h:(jump (b 3)).all (fun j=>doneAt (chip (b 3)) solid behindH ⟨true,true,true⟩ j==1) = true := by
      cases b 3 <;> decide +kernel
    exact eq_of_beq (List.all_eq_true.mp h _ phase)
  | succ r ih =>
    rw [inside,shape _ (by omega) (by omega),shape _ (by omega) (by omega),
      ←pair (3+2*r) (by omega) (by omega) (by omega)]
    apply ih _ (fun b l u=>shape _ l (by omega)) (fun b l u=>pair _ l (by omega))
    have a:(jump (b (3+2*r+2))).all (fun j=>decide
      (stride (chip (b (3+2*r+2))) (chip (b (3+2*r))) j ∈ jump (b (3+2*r)))) = true := by
      cases b (3+2*r+2) <;> cases b (3+2*r) <;> decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp a _ phase)
#print axioms left
#print axioms tip
end Ledge
end
end Screen.Coast
