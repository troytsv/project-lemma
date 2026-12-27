import DuoPassJCore
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

namespace Word
def form (p h : Bool) : Joint := ⟨p,true,h,true⟩
def root (b p q : Bool) : Stamp :=
 ⟨openAt (form p (!b)) (form p true) (form q true) 7,b,q,0⟩
def broken (b : Bool) : Stamp :=
 ⟨openAt (form true (!b)) solid first 7,b,true,1⟩
def branch (q : Bool) : Stamp :=
 ⟨openAt solid behindH (form q true) 7,false,q,if q then 3 else 4⟩

def route (s : Stamp) (p q h : Bool) (d : Nat) : Stamp :=
 ⟨stride (form p true) (form q h) s.active,s.tip,q,d⟩

def onward (s : Stamp) (q : Bool) :=
 route s s.prev q true (if s.debt=3 ∧ !q then 4 else s.debt)
def splitA (s : Stamp) := route s s.prev true false 1
def unite (s : Stamp) (q : Bool) := route s false q true 2

def step (s : Stamp) :=
 (if s.debt≠1 then bits.map (onward s) else []) ++
 (if s.debt=0 then [splitA s] else []) ++
 (if s.debt=1 ∨ (s.debt=4 ∧ s.prev) then bits.map (unite s) else [])

def stop (s : Stamp) :=
 if s.debt=1 ∨ (s.debt=4 ∧ s.prev) then
  doneAt behindH solid behindH ⟨true,true,s.tip⟩ s.active
 else if s.debt=2 then
  doneAt (form s.prev true) solid behindH ⟨true,true,s.tip⟩ s.active
 else 1

def roots := (bits.flatMap fun b=>bits.flatMap fun p=>bits.map (root b p)) ++
  bits.map broken ++ bits.map branch

def pool : List Stamp := [
 ⟨179,true,true,0⟩,⟨177,true,false,0⟩,⟨200,false,true,0⟩,⟨198,false,false,0⟩,
 ⟨178,true,true,1⟩,⟨199,false,true,1⟩,⟨216,false,true,3⟩,⟨197,false,false,4⟩,
 ⟨178,true,false,0⟩,⟨730,true,true,0⟩,⟨692,true,false,0⟩,⟨731,true,true,1⟩,
 ⟨215,false,true,0⟩,⟨176,true,true,2⟩,⟨178,true,false,2⟩,⟨197,false,true,2⟩,
 ⟨199,false,false,2⟩,⟨199,false,true,4⟩,⟨176,true,true,0⟩,⟨691,true,true,2⟩,
 ⟨731,true,false,2⟩,⟨774,false,false,2⟩,⟨689,true,false,2⟩]

theorem init : roots.all (fun s=>decide (s∈pool)) = true := by decide +kernel
theorem passStep : pool.all (fun s=>(step s).all (fun t=>decide (t∈pool))) = true := by decide +kernel
theorem endStep : pool.all (fun s=>decide (stop s=1)) = true := by decide +kernel
theorem atStart {s} (h : s ∈ roots) : s ∈ pool :=
  of_decide_eq_true (List.all_eq_true.mp init _ h)
theorem atStep {s s'} (h : s ∈ pool) (n : s' ∈ step s) : s' ∈ pool :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp passStep _ h) _ n)
theorem atStop {s} (h : s ∈ pool) : stop s=1 :=
  of_decide_eq_true (List.all_eq_true.mp endStep _ h)
theorem fromRoot (b p q : Bool) : root b p q ∈ pool := by
  apply atStart;cases b <;> cases p <;> cases q <;> decide
theorem fromBroken (b : Bool) : broken b ∈ pool := by apply atStart;cases b <;> decide
theorem fromBranch (q : Bool) : branch q ∈ pool := by apply atStart;cases q <;> decide
theorem bitMem (b : Bool) : b∈bits := by cases b <;> decide
theorem more {s : Stamp} (h : s ∈ pool) (d : s.debt≠1) (q : Bool) : onward s q ∈ pool := by
  apply atStep h;unfold step;rw [ite_eq_left d]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨q,bitMem q,rfl⟩))
theorem fracture {s : Stamp} (h : s ∈ pool) (d : s.debt=0) : splitA s ∈ pool := by
  apply atStep h;unfold step;rw [ite_eq_left d]
  exact List.mem_append_left _ (List.mem_append_right _ (.head _))
theorem meet {s : Stamp} (h : s ∈ pool) (d : s.debt=1 ∨ s.debt=4 ∧ s.prev=true) (q : Bool) : unite s q ∈ pool := by
  apply atStep h;unfold step;rw [ite_eq_left d]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨q,bitMem q,rfl⟩)
#print axioms passStep
end Word

end
end Screen.DuoPass.Y.Jump

