import FanFifthEndQuarters
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

open FifthHigh
theorem Port.north (s : Bounds a c k m) (g : Port a c k m i j P)
    (_p : P x) (b : x<3*a) (q : cut a c P x y) (d : 4*a<y) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have par:=g.par
  obtain ⟨l,u,v,w⟩:=g.cap _ q.1 d
  have h:=q.2;unfold D at h
  obtain ⟨y',l',u',q',neq⟩:=popOther (by omega : 4*a+k+1≤y) (by omega) q.1 g.ev
  have v': i=2→j≤m-3 := by intro ii;have :=v ii;have g:= (g.cap _ q' (by omega));have :=g.2.2.1 ii;omega
  have v'': i=2→2*a+k+j<x := by intro ii;have :=v ii;omega
  have x': 2*a+k+4≤x:=by omega
  clear l u v w h q' l' u' neq
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:2*a≤x)
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega:k≤z)
  by_cases e:t=m
  · subst t
    by_cases b:i=3
    · subst i;exact (g.nest s).reject
    refine (northM s g.f ((g.q 0 (by omega)).mpr (by omega))
      (by rw [g.q _ (by omega)];omega) ((g.q _ (by omega)).mpr (by omega)) ?_).reject
    have e:=popDrop (Q:=P) (P:=fun z=>z≠3*a+2)
      (by omega : 3*a+2≤3*a+j) (by omega : 3*a+j<3*a+(m-3)+1) (by omega) (by
        intro z l u;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤z)
        rw [g.q _ (by omega)];omega)
    have c₁:=popDrop (P:=fun _=>True) (Q:=fun z=>z≠3*a+2)
      (Nat.le_refl (3*a+2)) (by omega : 3*a+2<3*a+(m-3)+1) trivial (by intro z l u;simp)
    rw [popfull (P:=fun _=>True) (by intros;trivial)] at c₁
    omega
  have q0 : P (3*a) := (g.q 0 (by omega)).mpr (by omega)
  have q1 : ¬P (3*a+1) := by rw [g.q _ (by omega)];omega
  let a' := pop P (3*a+2) (3*a+(m-3)+1)
  refine (northN s g.f q0 q1 (by omega : 4≤t) (by omega) ((g.q _ (by omega)).mpr (by omega))
    (fun z l h=>(g.q _ (by omega)).mpr (by omega)) (decide (a'%2=1)) ?_).reject
  change a'%2=_
  by_cases t:a'%2=1 <;> simp [t] <;> omega

#print axioms Port.north
end
end Screen.DuoPass.FanFifth

