import ForkDryFanState
namespace Screen.DuoPass.FanFifth.WideSplit
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y b t : Nat} {P Q F : Board}
open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass

variable {g : Nat → Joint}

theorem add (l : 2≤i) : pop F 2 (i+1)=pop F 2 i+bit F i := by rw [pop,ite_eq_left l]

theorem adjust {e:Bool} {s p q:Nat} (d:(e,s,p)∈states) (z:p=q) : (e,s,q)∈states := z ▸ d
theorem below (e : Bool) (r s : Nat) (a:g 1=behindH)
    (all : ∀ z, 2≤z → z<3+2*r+1 → g z∈ordinary ∧ miss (g z)=bit F z)
    (st : (e,s,pop F 2 (3+2*r+1)%2)∈states) :
    CrestRead.inside g ⟨true,true,e⟩ r s=1 := by
  induction r generalizing s with
  | zero =>
    obtain ⟨v,v'⟩:=all 3 (by omega) (by omega)
    obtain ⟨w,w'⟩:=all 2 (by omega) (by omega)
    rw [CrestRead.inside,a]
    apply (step e _ _ _ _ st v w).2
    rw [v',w',add (by omega),add (by omega),show pop F 2 2=0 from pop0 (by intros;omega)]
    omega
  | succ r ih =>
    obtain ⟨v,v'⟩:=all (3+2*r+2) (by omega) (by omega)
    obtain ⟨w,w'⟩:=all (3+2*r+1) (by omega) (by omega)
    rw [CrestRead.inside]
    apply ih _ (fun z l u=>all _ l (by omega))
    have d:=(step e _ _ _ _ st v w).1
    rw [v',w',add (by omega),show 3+2*(r+1)=3+2*r+1+1 by omega,add (by omega)] at d
    exact adjust d (by rw [show 3+2*r+2=3+2*r+1+1 by omega];omega)

theorem run (e u : Bool) (a:g 1=behindH)
    (l : 4≤b) (oe:b%2=0) (h:b≤3+2*r+1)
    (v : (g b,g (b-1))∈special)
    (z : pop F 2 (b+1)%2=1)
    (m₀ : miss (g b)=bit F b) (m₁ : miss (g (b-1))=bit F (b-1))
    (low : ∀ y,2≤y → y<b-1 → g y∈ordinary ∧ miss (g y)=bit F y)
    (high : ∀ y,b<y → y≤3+2*r+1 → g y=solid) :
    CrestRead.inside g ⟨true,true,e⟩ r (frame e u (g (3+2*r+1)))=1 := by
  induction r generalizing u with
  | zero =>
    obtain rfl:b=4:=by omega
    obtain ⟨w,w'⟩:=low 2 (by omega) (by omega)
    rw [CrestRead.inside,a]
    apply (trigger e u _ _ _ v w).2
    rw [add (by omega),add (by omega),add (by omega),show pop F 2 2=0 from pop0 (by intros;omega)] at z
    rw [m₀,m₁,w',show 4-1=3 from rfl];omega
  | succ r ih =>
    rw [CrestRead.inside]
    by_cases y:b=3+2*(r+1)+1
    · subst b
      obtain ⟨w,w'⟩:=low (3+2*r+1) (by omega) (by omega)
      apply below (F:=F) e r _ a (fun y l u=>low _ l (by omega))
      have d:=(trigger e u _ _ _ v w).1
      rw [m₀,m₁,w'] at d
      rw [add (by omega),add (by omega),show 3+2*(r+1)=3+2*r+1+1 by omega,add (by omega)] at z
      exact adjust d (by rw [show 3+2*(r+1)+1-1=3+2*r+1+1 by omega,show 3+2*(r+1)=3+2*r+1+1 by omega];omega)
    rw [high (3+2*(r+1)+1) (by omega) (by omega),fixedFrame,high _ (by omega) (by omega)]
    exact ih false (by omega) (fun j l h=>high _ l (by omega))

end
end Screen.DuoPass.FanFifth.WideSplit

