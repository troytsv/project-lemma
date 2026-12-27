import CoastPassSpine
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def signs := [Profile.pair,Profile.first,lastN,notch]

def marks : List (Nat × Nat × Nat) :=
 [(64,1,0),(66,0,0),(80,0,0),(81,1,0),(84,0,0),(85,0,1),(86,1,1),
 (98,1,1),(100,0,1),(101,1,0),(105,0,1),(106,0,0),(108,1,0),(110,0,1),
 (111,0,0),(112,0,0),(113,0,0),(114,0,0),(318,0,0),(330,1,0),(340,0,0),(341,1,0),(371,0,1)]

theorem preN {u v w : Joint}
    (h : (s,(space u.u+x+w.q.toNat+v.q.toNat+u.q.toNat)%2) ∈ leadN)
    (hu : u∈signs) (hv : v∈signs) (hw : w∈signs)
    (l : b+space w.u+space v.u+space u.u=1) :
    (openAt u v w s,x%2,b) ∈ marks := by
  have d : (leadN.all fun p=>signs.all fun u=> signs.all fun v=> signs.all fun w=>
      let j := space u.u + space v.u + space w.u
      if j≤1 then decide ((openAt u v w p.1,(p.2+space u.u+u.q.toNat+v.q.toNat+w.q.toNat)%2,1-j) ∈ marks)
      else true)=true := by decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp d _ h) _ hu) _ hv) _ hw
  simp only [ite_eq_left (show space u.u+space v.u+space w.u≤1 by omega),
    show 1-(space u.u+space v.u+space w.u)=b by omega,
    show ((space u.u+x+w.q.toNat+v.q.toNat+u.q.toNat)%2+space u.u+u.q.toNat+v.q.toNat+w.q.toNat)%2=x%2 by omega,decide_eq_true_eq] at g
  exact g

theorem nextN {u v : Joint}
    (h : (s,(x+v.q.toNat+u.q.toNat)%2,b+space v.u+space u.u) ∈ marks)
    (hu : u∈signs) (hv : v∈signs) :
    (stride u v s,x%2,b) ∈ marks := by
  have d : (marks.all fun p=>signs.all fun u=> signs.all fun v=>
      let j := space u.u + space v.u
      if j≤p.2.2 then decide ((stride u v p.1,(p.2.1+u.q.toNat+v.q.toNat)%2,p.2.2-j) ∈ marks)
      else true)=true := by decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp d _ h) _ hu) _ hv
  simp only [ite_eq_left (show space u.u+space v.u≤b+space v.u+space u.u by omega),
    show b+space v.u+space u.u-(space u.u+space v.u)=b by omega,
    show ((x+v.q.toNat+u.q.toNat)%2+u.q.toNat+v.q.toNat)%2=x%2 by omega,decide_eq_true_eq] at g
  exact g

theorem postN {u v w : Joint}
    (h : (s,(w.q.toNat+v.q.toNat+u.q.toNat)%2,space w.u+space v.u+space u.u) ∈ marks)
    (hu : u∈signs) (hv : v∈signs) (hw : w∈signs) (q : w.q=true) :
    doneAt u v w Profile.right s=1 := by
  have d : (marks.all fun p=>signs.all fun u=> signs.all fun v=> signs.all fun w=>
      if w.q=true ∧ (w.q.toNat+v.q.toNat+u.q.toNat)%2=p.2.1 ∧ space w.u+space v.u+space u.u=p.2.2 then
        doneAt u v w Profile.right p.1 == 1
      else true)=true := by decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp d _ h) _ hu) _ hv) _ hw
  simpa only [q,and_self,↓reduceIte,beq_iff_eq] using g

#print axioms preN
#print axioms nextN
#print axioms postN
end
end Screen.Coast.Narrow
