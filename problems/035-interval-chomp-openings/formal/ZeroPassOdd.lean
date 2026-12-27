import ZeroPassNorth
namespace Screen.Coast.Narrow.AtEnd
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

def qMark : List (Nat × Nat × Bool) :=
  [(64,1,false),(66,0,false),(106,0,false),(106,0,true),(108,1,false),
  (108,1,true),(318,0,false),(330,1,false),(340,0,true),(341,1,false),(341,1,true)]

def upBits := [Profile.pair,Profile.first]
def below := [lastN,notch]

def raised (q : Bool) (u v : Joint) : Bool := !v.q && (u.q || q)

theorem init {u v w : Joint}
    (h : (s,(1+x+w.q.toNat+v.q.toNat+u.q.toNat)%2) ∈ leadN)
    (hu : u∈below) (hv : v∈upBits) (hw : w∈upBits) :
    (openAt u v w s,x%2,raised false v w) ∈ qMark := by
  have d : (leadN.all fun p=>below.all fun u=> upBits.all fun v=> upBits.all fun w=>
      decide ((openAt u v w p.1,(p.2+1+u.q.toNat+v.q.toNat+w.q.toNat)%2,raised false v w) ∈ qMark))=true := by decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp d _ h) _ hu) _ hv) _ hw
  rw [show ((1+x+w.q.toNat+v.q.toNat+u.q.toNat)%2+1+u.q.toNat+v.q.toNat+w.q.toNat)%2=x%2 by omega] at g
  exact of_decide_eq_true g

theorem step {u v : Joint} {b : Bool}
    (h : (s,(x+v.q.toNat+u.q.toNat)%2,b) ∈ qMark)
    (hu : u∈upBits) (hv : v∈upBits) :
    (stride u v s,x%2,raised b u v) ∈ qMark := by
  have d : (qMark.all fun p=>upBits.all fun u=> upBits.all fun v=>
      decide ((stride u v p.1,(p.2.1+u.q.toNat+v.q.toNat)%2,raised p.2.2 u v) ∈ qMark))=true := by decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp d _ h) _ hu) _ hv
  rw [show ((x+v.q.toNat+u.q.toNat)%2+u.q.toNat+v.q.toNat)%2=x%2 by omega] at g
  exact of_decide_eq_true g

theorem endOk {u v w : Joint} {b : Bool}
    (h : (s,(w.q.toNat+v.q.toNat+u.q.toNat)%2,b) ∈ qMark)
    (hu : u∈upBits) (hv : v∈upBits) (hw : w∈upBits)
    (q : w.q || raised b u v) :
    doneAt u v w Profile.right s=1 := by
  have d : (qMark.all fun p=>upBits.all fun u=> upBits.all fun v=> upBits.all fun w=>
      if (w.q || raised p.2.2 u v)=true ∧ (w.q.toNat+v.q.toNat+u.q.toNat)%2=p.2.1 then
        doneAt u v w Profile.right p.1 == 1
      else true)=true := by decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp d _ h) _ hu) _ hv) _ hw
  simpa only [q,and_self,↓reduceIte,beq_iff_eq] using g

end
end Screen.Coast.Narrow.AtEnd
