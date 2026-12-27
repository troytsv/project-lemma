import GapPassHomeTrace
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shade
open ZeroRead
open ZeroRead.Spur
variable {p q w:Joint}

theorem flank (d:t=0 ∨ t=2) (h:(z,(x+gap q+gap p)%2)∈tab t)
    (l:p∈glyphs) (r:q∈glyphs) (v:(p.q=false ∧ q.q=true) ∨ p.q=q.q ∧ t=0):
    (stride p q z,x%2) ∈ tab 0:=by
  have g:((tab t).all fun a=>glyphs.all fun b=>glyphs.all fun c=>
    if ((!b.q && c.q) || ((b.q==c.q) && t==0)) then
      decide ((stride b c a.1,(a.2+gap b+gap c)%2) ∈ tab 0) else true)=true:=by
    rcases d with rfl|rfl <;> decide +kernel
  have f:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp g _ h) _ l) _ r
  have b:((!p.q && q.q) || ((p.q==q.q) && t==0))=true:=by
    rcases v with ⟨u,w⟩|⟨u,w⟩ <;> simp [u,w]
  rw [show ((x+gap q+gap p)%2+gap p+gap q)%2=x%2 by omega] at f
  simpa only [b,ite_true,decide_eq_true_eq] using f

theorem shut (h:(z,(gap w+gap q+gap p)%2)∈tab 0)
    (l:p∈glyphs) (r:q∈glyphs) (u:w∈glyphs) (v:p.q=q.q) (a:w.q=false):
    doneAt p q w Profile.right z=0:=by
  have g:=(show ((tab 0).all fun d=>glyphs.all fun i=>glyphs.all fun j=>glyphs.all fun k=>
    if (!k.q && i.q==j.q) && decide ((gap k+gap j+gap i)%2=d.2) then
      doneAt i j k Profile.right d.1 == 0 else true)=true by decide +kernel)
  have f:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp g _ h) _ l) _ r) _ u
  simpa [v,a] using f

#print axioms flank
#print axioms shut
end Shade
end
end Screen.DuoPass.Film
