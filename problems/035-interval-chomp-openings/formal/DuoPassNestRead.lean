import DuoPassShadeDone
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

def Co (m i b t x : Nat) := (x=182 ∨ x=181 ∨ x=736) ∧ (x≠182 ↔ i+1≤t ∧ t<b ∧ b≤m-2)
variable {v : Nat}

theorem flow (il:4≤i) (ie:i%2=0) (ib:i≤b) (d:b≠i+1)
    (r:b≤m-2 ∨ i=m-2 ∧ m-2<b)
    (u:t≤m-3) (e:t%2=1)
    (z:Co m i b t v)
    (a b' : Bool)
    (q : t<i → (a=true ↔ b'=true))
    (p : i≤t → (a=true ↔ t≠i+1 ∧ t≠b))
    (w : i≤t → (b'=true ↔ t-1≠i+1 ∧ t-1≠b)) :
    Co m i b (t-2) (stride ⟨a,true,false,true⟩ ⟨b',true,false,true⟩ v) := by
  have st : stride ⟨a,true,false,true⟩ ⟨b',true,false,true⟩ v =
      if a=b' then (if a=true ∧ v=181 then 736 else v)
      else if v=182 then 736 else if a=true then 735 else 182 := by
    obtain ⟨h,_⟩:=z
    rcases h with rfl|rfl|rfl <;> cases a <;>cases b' <;> decide +kernel
  rw [st]
  unfold Co at *
  by_cases h:t<i
  · rw [Bool.eq_iff_iff.mpr (q h)]
    rw [ite_eq_left rfl];split<;>omega
  specialize p (by omega)
  specialize w (by omega)
  cases a <;> cases b' <;> simp at * <;> repeat' first | omega | split

theorem parse (n:Nat) (il:4≤i) (ie:i%2=0) (ib:i≤b) (d:b≠i+1)
    (r:b≤m-2 ∨ i=m-2 ∧ m-2<b) (u:3+2*n≤m-3)
    (z:Co m i b (3+2*n) v)
    (one:joint a k P 1=Profile.pair)
    (pattern:∀ j,2≤j → j≤3+2*n → joint a k P j=⟨(joint a k P j).q,true,false,true⟩)
    (pairs:∀ j,2≤j → j<i → j%2=0 → ((joint a k P j).q=true ↔ (joint a k P (j+1)).q=true))
    (rest:∀ j,i≤j → j≤3+2*n → ((joint a k P j).q=true ↔ j≠i+1 ∧ j≠b)) :
    CrestRead.inside (joint a k P) Profile.right n v = 1 := by
  induction n generalizing v with
  | zero =>
    have :v=182:=by unfold Co at z;omega
    have t:=pairs 2 (by omega) (by omega) rfl
    rw [CrestRead.inside,one,pattern 2 (by omega) (by omega),pattern 3 (by omega) (by omega),this]
    cases h₂:(joint a k P 2).q <;>cases h₃:(joint a k P 3).q <;>
      rw [h₂,h₃] at t <;> first | decide +kernel | simp at t
  | succ n ih =>
    rw [CrestRead.inside]
    apply ih (by omega) _ (fun j l u=>pattern _ l (by omega)) (fun j l u=>rest _ l (by omega))
    rw [pattern (3+2*n+2) (by omega) (by omega),pattern (3+2*n+1) (by omega) (by omega)]
    refine flow il ie ib d r (by omega) (by omega) z _ _ ?_ ?_ ?_
    · intro l
      exact (pairs (3+2*n+1) (by omega) (by omega) (by omega)).symm
    · intro l;exact rest _ l (by omega)
    intro l;exact rest _ (by omega) (by omega)
end Nest
end
end Screen.DuoPass.Film
