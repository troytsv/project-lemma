import CrestPassShearRead
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k m i j x y z u v n t r b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
namespace Shear

theorem extend (n:Nat) (one:joint a k P 1=behindH)
    (l:4≤t) (u:t≤3+2*n)
    (f:∀ j,2≤j→j<t→joint a k P j∈chars)
    (hi:∀ j,t<j→j≤3+2*n→joint a k P j=solid)
    (special : (r=177 ∧ CrestPass.remains a k P (t-1)%2=0 ∧
      (joint a k P t=Profile.first ∨ t%2=0 ∧ joint a k P t=behindH)) ∨
      (r=179 ∧ CrestPass.remains a k P (t-1)%2=1 ∧ t%2=0 ∧ joint a k P t=Profile.first)) :
    run a k n r P:=by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold run;rw [CrestRead.inside]
    by_cases v:t≤3+2*n
    · rw [hi _ (by omega) (by omega),hi _ (by omega) (by omega)]
      have e:stride solid solid r=r:=by
        rcases special with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
      rw [e];exact ih v (fun j l u=>hi _ l (by omega))
    apply loop n one (fun j l u=>f _ l (by omega))
    rcases (by omega : t=3+2*n+2 ∨ t=3+2*n+1) with e|e
    · have g: r=177 ∧ CrestPass.remains a k P (3+2*n+1)%2=0 ∧ joint a k P t=Profile.first := by
        rw [show 3+2*n+1=t-1 by omega]
        rcases special with ⟨rfl,g,p|p⟩|d
        · exact ⟨rfl,g,p⟩
        all_goals omega
      have rem:=g.2.1;rw [follows _ _ _ (by omega)] at rem
      rw [←e,g.2.2,g.1]
      have w:=f (3+2*n+1) (by omega) (by omega)
      simp only [chars,List.mem_cons,List.not_mem_nil,or_false] at w
      rcases w with w|w <;> rw [w] at rem ⊢
      · rw [show gap solid=0 by decide] at rem
        rw [show CrestPass.remains a k P (3+2*n)%2=0 by omega];decide +kernel
      rw [show gap behindH=1 by decide] at rem
      rw [show CrestPass.remains a k P (3+2*n)%2=1 by omega];decide +kernel
    rw [hi _ (by omega) (by omega),←e,show 3+2*n=t-1 by omega]
    rcases special with ⟨rfl,g,p|p⟩|⟨rfl,g,_,p⟩
    · rw [p,g];decide +kernel
    · rw [p.2,g];decide +kernel
    rw [p,g];decide +kernel

#print axioms extend

end Shear
end
end Screen.DuoPass.FifthHigh
