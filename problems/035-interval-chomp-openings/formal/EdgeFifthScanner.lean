import EdgeFifthQClear
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 200000
set_option maxRecDepth 5000

/-- At a cut in the reading order, the first number is the previous
state of the game computation. The second is the remaining input class. -/
structure Scanner where
  bank : List (Nat × Nat)
  tip : Tip
  pairs : Nat → List (Joint × Joint × Nat)
  final : Nat → List (Joint × Joint × Joint)
  expected : Nat

def running (sc : Scanner) :=
  sc.bank.all fun e => (sc.pairs e.2).all fun p =>
    decide ((stride p.1 p.2.1 e.1,p.2.2) ∈ sc.bank)
def stopping (sc : Scanner) :=
  sc.bank.all fun e => (sc.final e.2).all fun p =>
    decide (doneAt p.1 p.2.1 p.2.2 sc.tip e.1 = sc.expected)

theorem scan {sc : Scanner} (l : running sc=true) (r : stopping sc=true)
    {g : Nat → Joint} {s : Nat} (v : Nat → Nat) (n : Nat)
    (start : (s,v (3+2*n)) ∈ sc.bank)
    (next : ∀ j, 5≤j → j≤3+2*n → j%2=1 → (g j,g (j-1),v (j-2)) ∈ sc.pairs (v j))
    (endAt : (g 3,g 2,g 1) ∈ sc.final (v 3)) :
    CrestRead.inside g sc.tip n s=sc.expected := by
  induction n generalizing s with
  | zero =>
    rw [CrestRead.inside]
    have check := List.all_eq_true.mp (List.all_eq_true.mp r _ start) _ endAt
    rw [decide_eq_true_eq] at check
    exact check
  | succ n ih =>
    rw [CrestRead.inside]
    apply ih _ (fun j l u=>next j l (by omega))
    have d:=next (3+2*n+2) (by omega) (by omega) (by omega)
    rw [show 3+2*n+2-2=3+2*n by omega,show 3+2*n+2-1=3+2*n+1 by omega] at d
    rw [show 3+2*(n+1)=3+2*n+2 by omega] at start
    have check := List.all_eq_true.mp (List.all_eq_true.mp l _ start) _ d
    rw [decide_eq_true_eq] at check
    exact check

abbrev Graph := Nat → List (Joint × Nat)

def byTwo (g : Graph) (i : Nat) :=
  (g i).flatMap fun a=>(g a.2).map fun b=>(a.1,b.1,b.2)
def byEnd (g : Graph) (e : Nat → List (Joint × Joint)) (i : Nat) :=
  (g i).flatMap fun a=>(e a.2).map fun b=>(a.1,b.1,b.2)

def enter (sc : Scanner) (g base : Graph) (q : Nat) :=
  (base 1).all fun a => (base a.2).all fun b => (g b.2).all fun d =>
    decide ((openAt a.1 b.1 d.1 q,d.2) ∈ sc.bank)

theorem follow {g base : Graph} {e : Nat → List (Joint × Joint)}
    {states : List (Nat × Nat)} {z : Tip} {q : Nat}
    (start : enter ⟨states,z,byTwo g,byEnd g e,0⟩ g base q=true)
    (step : running ⟨states,z,byTwo g,byEnd g e,0⟩=true)
    (last : stopping ⟨states,z,byTwo g,byEnd g e,0⟩=true)
    {f : Nat → Joint} (v : Nat → Nat) (n : Nat)
    (a : (f (3+2*n+3),v (3+2*n+2)) ∈ base 1)
    (b : (f (3+2*n+2),v (3+2*n+1)) ∈ base (v (3+2*n+2)))
    (mid : ∀ j, 3≤j → j≤3+2*n+1 → (f j,v (j-1)) ∈ g (v j))
    (bottom : (f 2,f 1) ∈ e (v 2)) :
    CrestRead.inside f z n (header n f q)=0 := by
  refine scan (g:=f) (s:=header n f q) step last v n ?_ ?_ ?_
  · have d:=mid (3+2*n+1) (by omega) (by omega)
    rw [show 3+2*n+1-1=3+2*n by omega] at d
    have check := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp start _ a) _ b) _ d
    rw [decide_eq_true_eq] at check
    exact check
  · intro j l u _
    have d:=mid (j-1) (by omega) (by omega)
    rw [show j-1-1=j-2 by omega] at d
    exact List.mem_flatMap.mpr ⟨_,mid j (by omega) (by omega),List.mem_map.mpr ⟨_,d,rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨_,mid 3 (by omega) (by omega),List.mem_map.mpr ⟨_,bottom,rfl⟩⟩
#print axioms follow
end
end Screen.DuoPass.EdgeFifth.Solo
