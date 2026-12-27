import CrestPassLakeBand
import ZeroPassLift
import ZeroPassClose2
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
namespace Bay
open Lake
variable {h : Nat} {f : Nat → Joint} {w z₀ : Tag}

def tw (j:Nat):Nat:=if j=3 then 4 else if j=4 then 3 else j
def alt (f:Nat→Joint) (j : Nat) : Joint := { f j with q:=(f (tw j)).q }

def allowed (w:Tag) : List Context := match w with
| .flat => [.boot 73,.boot 60,.step 249,.step 261,.step 355,.step 370,.step 380,.step 386,.step 413,.step 415,.step 416,.step 458,.step 663,.step 699]
| .north => []
| _ => states w

theorem prog {p q:Joint} {c:Context} (d:c∈allowed w) (e:(z₀,p,q)∈arrows w) :
    takeTwo p q c∈allowed z₀:=by
  have stable : c∈states w:=by
    cases w <;> try exact d
    case north => exact False.elim (List.not_mem_nil d)
    have t: ((allowed .flat).all fun s=>decide (s∈states .flat))=true:=by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp t c d)
  by_cases g:z₀=.flat ∨ z₀=.north
  case neg =>
    have q: allowed z₀=states z₀:=by cases z₀ <;> first | rfl | exact False.elim (g (by decide))
    rw [q]; exact progress stable e
  have ok : ((allowed w).all fun s => (arrows w).all fun a =>
    if a.1=.flat ∨ a.1=.north then decide (takeTwo a.2.1 a.2.2 s ∈ allowed a.1) else true) = true := by
    cases w <;> decide +kernel
  rw [List.all_eq_true] at ok
  specialize ok c d
  rw [List.all_eq_true] at ok
  specialize ok (z₀,p,q) e
  dsimp only at ok
  rw [ite_eq_left g] at ok
  exact of_decide_eq_true ok

theorem stop {p q y z:Joint} {c:Context} (d:c∈allowed w) (e:(p,q,y,z)∈final w)
    (b:w=.dp→y.q=true):
    doneAt {q with q:=p.q} y z Profile.right (takeOne {p with q:=q.q} c)=1:=by
  have ok : ((allowed w).all fun s => (final w).all fun a =>
    if w=.dp ∧ a.2.2.1.q=false then true else
      doneAt {a.2.1 with q:=a.1.q} a.2.2.1 a.2.2.2 Profile.right (takeOne {a.1 with q:=a.2.1.q} s) == 1) = true := by
    cases w <;> decide +kernel
  rw [List.all_eq_true] at ok
  specialize ok c d
  rw [List.all_eq_true] at ok
  specialize ok _ e
  rw [ite_eq_right (show ¬(w=.dp ∧ y.q=false) by rintro ⟨h,t⟩;rw [b h] at t;contradiction)] at ok
  exact beq_iff_eq.mp ok

theorem stopTwo {c:Context} (d:c∈allowed .hgap):
    doneAt solid behindH behindH Profile.right (takeOne behindH c)=1:=by
  have ok : ((allowed .hgap).all fun s =>
    doneAt solid behindH behindH Profile.right (takeOne behindH s) == 1)=true:=by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp ok c d)
#print axioms stop
#print axioms prog
#print axioms stopTwo
end Bay
end
end Screen.DuoPass.FifthHigh
