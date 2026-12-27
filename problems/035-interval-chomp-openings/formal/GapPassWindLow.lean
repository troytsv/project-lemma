import GapPassWindPath
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
namespace Wind
variable {h v b d : Nat}


variable {F:Nat→Joint} {L L':Stage} {p q:Joint}

theorem climb (e:(F x,F (x-1),L')∈arrows L) (b:Trace F L' (x-2)) (v:2≤x) :
    Trace F L x:=by
  have g:=Trace.step (l:=L) (by rwa [Nat.sub_add_cancel v,show x-2+1=x-1 by omega]) b
  rwa [Nat.sub_add_cancel v] at g

theorem pad (start:Trace F L t) (u:t≤r) (e:t%2=r%2)
    (f:∀ x,t<x → x≤r → x%2=r%2 → (F x,F (x-1),L)∈arrows L) :
    Trace F L r:=by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases h:t=r
    · exact h ▸ start
    exact climb (f r (by omega) (by omega) rfl)
      (ih _ (by omega) (by omega) (by omega) (fun x l u p=>f x l (by omega) (by omega))) (by omega)

def Bottom (F:Nat→Joint) := F 1=behindH ∧ F 2=solid ∧ F 3=behindH

theorem finish (g:Bottom F) (v:3≤x) (o:x%2=1) (u:∀ i,4≤i→i≤x→F i=solid) :
    Trace F .f x:=by
  refine pad (t:=3) (.stop ?_) v (by omega) ?_
  · intro s h _;rw [g.2.2,g.2.1,g.1];exact of_decide_eq_true (jumpEnd h)
  intro i l t w;rw [u i (by omega) t,u _ (by omega) (by omega)];decide

theorem finishZ (g:F 1=Profile.pair ∧ F 2=dropD ∧ F 3=behindH)
    (v:3≤x) (o:x%2=1) (u:∀ i,4≤i→i≤x→F i=behindH) :
    Trace F .fz x:=by
  refine pad (t:=3) (.stop ?_) v (by omega) ?_
  · intro s h _;rw [g.2.2,g.2.1,g.1];exact of_decide_eq_true (jumpEnd h)
  intro i l t w;rw [u i (by omega) t,u _ (by omega) (by omega)];decide

theorem finishN (g:Bottom F) (v:5≤x) (o:x%2=1)
    (u:∀ i,5≤i→i≤x→F i=solid) (v4:F 4=first) :
    Trace F .fn x:=by
  refine pad (t:=5) (climb (L':=.fb) ?_ (.stop ?_) (by omega)) v (by omega) ?_
  · rw [u 5 (by omega) v,show 5-1=4 by omega,v4];decide
  · intro s h _;rw [g.2.2,g.2.1,g.1];exact of_decide_eq_true (jumpEnd h)
  intro i l t w;rw [u i (by omega) t,u _ (by omega) (by omega)];decide

theorem slash (l:4≤i) (u:i≤x) (o:x%2=1) (g:Bottom F)
    (hit:F i=p) (both:(p,solid,.f)∈arrows L ∧ (solid,p,.f)∈arrows L)
    (step:(solid,solid,L)∈arrows L)
    (full:∀ j,4≤j→j≤x→j≠i→F j=solid) : Trace F L x:=by
  let t:=if i%2=1 then i else i+1
  have v : 5≤t ∧ t≤x ∧ t%2=1 ∧ (i=t ∨ i=t-1):=by unfold t;split <;> omega
  refine pad (t:=t) (climb (L':=.f) ?_ (finish g (by omega) (by omega)
    (fun j l u=>full j l (by omega) (by omega))) (by omega)) (by omega) (by omega) ?_
  · rcases v.2.2.2 with a|a
    · rw [←a,hit,full _ (by omega) (by omega) (by omega)];exact both.1
    rw [full t (by omega) (by omega) (by omega),←a,hit];exact both.2
  intro j l u _
  rw [full j (by omega) u (by omega),full _ (by omega) (by omega) (by omega)];exact step
#print axioms slash
end Wind
end
end Screen.Coast.GapPass
