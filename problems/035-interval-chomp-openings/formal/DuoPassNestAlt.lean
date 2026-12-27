import DuoPassNestDown
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

open FifthHigh Narrow

namespace Nest

def F (x u:Bool) :Joint:=⟨x,true,u,true⟩
def Before (v:Nat):=v=216 ∨ v=200
def Beyond (v:Nat):=v=195 ∨ v=196

theorem before (h:Before v) : Before (stride solid solid v) := by
  rcases h with rfl|rfl <;> unfold Before <;> first|left;decide +kernel|right;decide +kernel

theorem hop (h:Before v) (r t:Bool) : Beyond (stride (F false r) (F true t) v) := by
  rcases h with rfl|rfl <;> cases r <;> cases t <;> unfold Beyond <;>
    first|left;decide +kernel|right;decide +kernel

theorem onwards (h:Beyond v) (p r t:Bool) : Beyond (stride (F p r) (F p t) v) := by
  rcases h with rfl|rfl <;> cases p <;> cases r <;> cases t <;> unfold Beyond <;>
    first|left;decide +kernel|right;decide +kernel

theorem trail (n:Nat) (il:4≤i) (ie:i%2=0)
    (z:if i+1≤3+2*n then Before v else Beyond v)
    (one:(joint a k P 1).q=false)
    (pattern:∀ j,1≤j → j≤3+2*n → joint a k P j=F (joint a k P j).q (joint a k P j).h)
    (pairs:∀ j,2≤j → j<i → j%2=0 → ((joint a k P j).q=true ↔ (joint a k P (j+1)).q=true))
    (turn:(joint a k P (i+1)).q=false) (last:(joint a k P i).q=true)
    (rest:∀ j,i+1<j → j≤3+2*n → joint a k P j=solid) :
    CrestRead.inside (joint a k P) Profile.right n v = 0 := by
  induction n generalizing v with
  | zero =>
    rw [ite_eq_right (by omega)] at z
    have t:=Bool.eq_iff_iff.mpr (pairs 2 (by omega) (by omega) rfl)
    rw [CrestRead.inside,pattern 1 (by omega) (by omega),pattern 2 (by omega) (by omega),
      pattern 3 (by omega) (by omega),one,t]
    rcases z with rfl|rfl <;> cases (joint a k P 3).q <;>
      cases (joint a k P 3).h <;> cases (joint a k P 2).h <;> cases (joint a k P 1).h <;>
      decide +kernel
  | succ n ih =>
    rw [CrestRead.inside]
    apply ih _ (fun j l u=>pattern _ l (by omega)) (fun j l u=>rest _ l (by omega))
    by_cases e:i+1≤3+2*n
    · rw [ite_eq_left (by omega)] at z
      rw [ite_eq_left e,rest _ (by omega) (by omega),rest _ (by omega) (by omega)]
      exact before z
    rw [ite_eq_right e,pattern _ (by omega) (by omega),pattern (3+2*n+1) (by omega) (by omega)]
    by_cases b:i=3+2*n+1
    · rw [ite_eq_left (by omega)] at z
      subst i;rw [turn,last];exact hop z _ _
    rw [ite_eq_right (by omega)] at z
    rw [Bool.eq_iff_iff.mpr (pairs (3+2*n+1) (by omega) (by omega) (by omega))]
    exact onwards z _ _ _
end Nest
end
end Screen.DuoPass.Film
