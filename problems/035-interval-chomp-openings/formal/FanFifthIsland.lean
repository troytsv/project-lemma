import FanFifthNorth
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

def calm (e : Bool) : Clock :=
  ⟨if e then [(176,0,0),(178,1,0),(179,0,0),(689,1,0),(691,0,0),(731,1,0)]
   else [(172,1,0),(175,0,0),(206,1,0),(212,0,0)],
  [solid,behindH],[(solid,behindH),(behindH,behindH)],e⟩
def crest : Clock := ⟨[(176,1,0),(177,0,0),(178,0,0),(690,1,0),(692,0,0),(730,1,0)],
  [solid,behindH],[(solid,behindH),(behindH,behindH)],false⟩
def inland : Clock := ⟨[(131,0,0),(143,0,0),(146,1,0),(204,1,0)],
  [solid,behindH],[(solid,behindH)],false⟩

theorem calmOk (e:Bool) : (calm e).valid=true := by cases e <;> decide +kernel
theorem crestOk : crest.valid=true := by decide +kernel
theorem inlandOk : inland.valid=true := by decide +kernel

def edgeState (e : Bool) := if e then 177 else 206
theorem spot {g : Nat → Joint} (n : Nat) (l:1≤n) (e:Bool)
    (u : ∀ j, 5≤j → j≤3+2*n → g j=solid)
    (f : ∀ j, 1≤j → j≤4 → g j=behindH) :
    CrestRead.inside g ⟨true,true,e⟩ n (edgeState e)=1 := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero =>
      rw [CrestRead.inside,CrestRead.inside,u 5 (by omega) (by omega),f 4 (by omega) (by omega),
        f 3 (by omega) (by omega),f 2 (by omega) (by omega),f 1 (by omega) (by omega)]
      cases e <;> decide +kernel
    | succ n ih =>
      rw [CrestRead.inside,u _ (by omega) (by omega),u _ (by omega) (by omega),
        show stride solid solid (edgeState e)=edgeState e by cases e <;> decide +kernel]
      exact ih (by omega) (fun _ l h=>u _ l (by omega))

theorem alone {g : Nat → Joint} (n : Nat)
    (f : g 1=behindH) (d : g 2=behindH)
    (h : ∀ j, 3≤j → j≤3+2*n → g j=solid) (v : i=175 ∨ i=212) :
    CrestRead.inside g ⟨true,true,true⟩ n i=1 := by
  induction n generalizing i with
  | zero =>
    rw [CrestRead.inside,h 3 (by omega) (by omega),d,f]
    rcases v with rfl|rfl <;> decide +kernel
  | succ n ih =>
    rw [CrestRead.inside,h _ (by omega) (by omega),h _ (by omega) (by omega)]
    apply ih (fun _ l u=>h _ l (by omega))
    rcases v with rfl|rfl <;> decide +kernel

theorem pier {g : Nat → Joint} (n : Nat) (l:4≤i) (h:i≤3+2*n)
    (f : g 1=behindH) (d : g 2=behindH)
    (v : ∀ j, 3≤j → j≤3+2*n → g j=if j=i then behindH else solid) :
    CrestRead.inside g ⟨true,true,true⟩ n 206=1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [CrestRead.inside,v _ (by omega) (by omega),v _ (by omega) (by omega)]
    by_cases u : i≤3+2*n
    · rw [ite_eq_right (by omega : 3+2*n+2≠i),ite_eq_right (by omega : 3+2*n+1≠i),
        show stride solid solid 206=206 by decide +kernel]
      exact ih u (fun _ a b=>v _ a (by omega))
    apply alone n f d
    · intro j b t;rw [v _ b (by omega),ite_eq_right (by omega : j≠i)]
    split <;> split <;> first | omega | decide +kernel

end
end Screen.DuoPass.FanFifth
