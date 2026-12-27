import DuoPassJCross
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem Position.last (s : Bounds a c k m) (g : Position a c k m j t P)
    (p : Frame a k m j P) (l : j+3≤m) (q : P (4*a+k+m)) (e : ¬Extra a m j P)
    (w : x=m-1 ∨ x=a) : Reply a c k m j x P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  have h :=strip s g.f (i:=m) (by omega) (by omega) q
  have allQ (z) (b : j<z) (u : z≤a) : P (3*a+z) := by
    by_cases d : z=a
    · rw [d,show 3*a+a=4*a by omega,p.same s,Nat.add_assoc]
      exact h _ (by omega) (by omega)
    by_cases d : m≤z
    · exact h z d (by omega)
    by_cases r : z%2=0
    · exact Classical.byContradiction (fun n=>e ⟨z,b,by omega,r,n⟩)
    rw [p.lo z (by omega) (by omega) (by omega) (by omega),Nat.add_assoc (3*a)]
    by_cases d' : z+1=m
    · exact h _ (by omega) (by omega)
    exact Classical.byContradiction (fun n=>e ⟨z+1,by omega,by omega,by omega,n⟩)
  have xrow (r) (l : r≤m) (v : 1≤r) :=g.xrow s r v l
  have cap (r) (v : m<r) (d : P (4*a+r)) : k+j+1≤r ∧ r≤k+m := by
    have :=g.top _ d;omega
  have hi (z) (l : j≤z) (u : z<a) : P (3*a+z) ↔ z≠j := by
    by_cases b : z=j
    · subst z;simp [g.miss]
    exact iff_of_true (allQ _ (by omega) (by omega)) b
  rcases w with rfl|rfl
  · refine ⟨k+m,⟨allQ _ (by omega) (by omega),by unfold D;omega⟩,.inl ?_⟩
    refine Narrow.xBack s (backGuard s) (kept s.toSize g.f (by omega) (by omega)) j t
      g.l l g.o g.e g.tl g.tu ?_ ?_ ?_ ?_
    · intro z v;exact ⟨⟨g.low _ v,by unfold D;omega⟩,by unfold D;omega⟩
    · intro z l u b
      rw [duo_eq,duo_eq,p.lo z l (by omega) b (by omega)]
      exact and_congr_right fun _=>by unfold Gone D;omega
    · intro z l u;rw [duo_eq,hi z l u];unfold Gone D;omega
    intro z;rw [duo_eq];unfold Gone D
    by_cases v : z=0
    · rw [v,show 4*a+0=3*a+a by omega,and_iff_right (allQ _ (by omega) (by omega))];omega
    by_cases b : z≤m
    · rw [xrow z b (by omega)];omega
    have :=cap z (by omega);omega
  refine ⟨m+1,⟨allQ _ (by omega) (by omega),by unfold D;omega⟩,.inl ?_⟩
  refine Narrow.xOdd s (endGuard s) (kept s.toSize g.f (by omega) (by omega)) j t
    g.l g.u g.o g.e g.tl g.tu ?_ ?_ ?_ ?_
  · intro z v;exact ⟨⟨g.low _ v,by unfold D;omega⟩,by unfold D;omega⟩
  · intro z l u b
    rw [duo_eq,duo_eq,p.lo z l (by omega) b (by omega)]
    exact and_congr_right fun _=>by unfold Gone D;omega
  · intro z l u;rw [duo_eq,hi z l u];unfold Gone D;omega
  intro z;rw [duo_eq];unfold Gone D
  by_cases v : z=0
  · omega
  by_cases b : z≤m
  · rw [xrow z b (by omega)];omega
  have :=cap z (by omega);omega

theorem Position.handle (s : Bounds a c k m) (g : Position a c k m j t P)
    (p : Frame a k m j P) (l : j<i) (u : i≤m) (e : i%2=0)
    (v : P (4*a+k+i)) (px : P (3*a+x))
    (a' : x=k+i+1 ∨ (i=j+1 ∧ x=2) ∨ (j+1<i ∧ x=i-1)) :
    Reply a c k m j x P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  by_cases r : i=j+1
  · subst i
    by_cases h : x=2
    · exact g.crossHere s p v (.inl ⟨h,rfl⟩) px
    exact g.crossHere s p v (.inr ⟨rfl,by omega⟩) px
  by_cases q : i=m → Extra a m j P
  · by_cases c : x=k+i+1
    · exact g.crossLater s p (by omega) u e v (.inr ⟨rfl,c⟩) q
    exact g.crossLater s p (by omega) u e v (.inl ⟨by omega,rfl⟩) q
  have b : i=m := Classical.byContradiction (fun h=>q (fun d=>False.elim (h d)))
  subst i
  exact g.last s p (by omega) v (fun h=>q (fun _=>h)) (by omega)
#print axioms Position.handle

end
end Screen.DuoPass.Y.Jump

