import FanFifthFront
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 270000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
def tiles : List (Joint × Joint) :=
  [(first,behindH),(pair,solid),(behindH,first)]
def bottom : List (Joint × Joint) := [(solid,behindH),(behindH,solid)]
def baseState (e : Bool) := if e then 179 else 175
def frame (e u : Bool) (h : Joint) : Nat :=
  if u then openAt first (if e then solid else first) h 7 else stride solid h (baseState e)

theorem fixedFrame (e u : Bool) : frame e u solid = baseState e := by
  cases e <;> cases u <;> decide +kernel

theorem tileStep (e u : Bool) {h g : Joint} (b : (h,g)∈tiles) :
    let s:=stride g solid (frame e u h)
    stride solid solid s=s := by
  simp only [tiles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at b
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases e <;> cases u <;> decide +kernel

theorem tileEnd (e u : Bool) {h g p q : Joint} (b : (h,g)∈tiles) (d : (p,q)∈bottom) :
    let s:=frame e u h
    doneAt p q behindH ⟨true,true,e⟩ (stride g behindH s)=1 ∧
    doneAt p q behindH ⟨true,true,e⟩ (stride solid behindH (stride g solid s))=1 := by
  have w : (tiles.all fun t=>bottom.all fun b=>[true,false].all fun e=>[true,false].all fun u=>
      let s:=frame e u t.1
      decide (doneAt b.1 b.2 behindH ⟨true,true,e⟩ (stride t.2 behindH s)=1 ∧
        doneAt b.1 b.2 behindH ⟨true,true,e⟩ (stride solid behindH (stride t.2 solid s))=1))=true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp w _ b) _ d) e (by cases e <;> simp)) u (by cases u <;> simp))

theorem tilesStay {g : Nat → Joint} {s : Nat} (r : Nat) (e : Bool)
    (a : g 1=behindH) (c : g 4=behindH)
    (d : stride solid solid s=s)
    (done : doneAt (g 3) (g 2) behindH ⟨true,true,e⟩ (stride solid behindH s)=1)
    (rest : ∀ j, 5≤j → j≤3+2*(r+1) → g j=solid) :
    CrestRead.inside g ⟨true,true,e⟩ (r+1) s=1 := by
  induction r with
  | zero =>
    rw [CrestRead.inside,CrestRead.inside,c,a,rest 5 (by omega) (by omega)]
    exact done
  | succ r ih =>
    rw [CrestRead.inside,rest _ (by omega) (by omega),rest _ (by omega) (by omega),d]
    exact ih (fun j l h=>rest _ l (by omega))

theorem tilesRun {g : Nat → Joint} {r t : Nat} (e u : Bool)
    (a : g 1=behindH) (b : (g 3,g 2)∈bottom) (c : g 4=behindH)
    (l : 6≤t) (oe : t%2=0) (h : t≤3+2*(r+1)+1)
    (z : (g t,g (t-1))∈tiles)
    (rest : ∀ j,5≤j → j≤3+2*(r+1)+1 → j≠t → j≠t-1 → g j=solid) :
    CrestRead.inside g ⟨true,true,e⟩ (r+1) (frame e u (g (3+2*(r+1)+1)))=1 := by
  induction r generalizing u with
  | zero =>
    rw [CrestRead.inside,CrestRead.inside,c,a]
    obtain rfl:t=6:=by omega
    exact (tileEnd e u z b).1
  | succ r ih =>
    rw [CrestRead.inside]
    by_cases w : t=3+2*(r+1)+2+1
    · subst t
      rw [rest (3+2*(r+1)+1) (by omega) (by omega) (by omega) (by omega)]
      rw [show 3+2*(r+1)+2+1-1=3+2*(r+1)+2 from rfl] at z
      exact tilesStay r e a c (tileStep e u z) (tileEnd e u z b).2
        (fun j l h=>rest _ l (by omega) (by omega) (by omega))
    rw [rest (3+2*(r+1+1)+1) (by omega) (by omega) (by omega) (by omega),fixedFrame,
      rest (3+2*(r+1)+2) (by omega) (by omega) (by omega) (by omega)]
    exact ih false (by omega) (fun j l h=>rest _ l (by omega))

#print axioms tilesRun
end
end Screen.DuoPass.FanFifth
