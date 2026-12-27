import DuoPassOddWalk
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Tides
open Islands Screen.DuoPass.FifthHigh
variable {l u r' : Nat}


theorem close (s : Bounds a c k n) (h : Islands.Core a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (e : pop P (4*a+2) (4*a+n+1)%2=0)
    (g : pop P (4*a+k+1) (5*a)%2=0)
    (few : pop (CrestPass.hole a P) (n+1) (k+1) ≤ 2) :
    Loss a c off P := by
  by_cases w : ∃ z, 4*a+k+1≤z ∧ z<5*a ∧ P z
  · obtain ⟨z,l,u,p⟩:=w
    exact bothFree s (pureY s) h.f h.q0 h.q1 h.cap e g d (h.fill s p l u) h.gap
  refine xEven s h.f h.q0 h.q1 ?_ e d few
  intro z r;rcases h.cap _ r with t|t|t
  · exact .inl t
  · exact .inr t
  exact False.elim (w ⟨_,t.1,t.2,r⟩)

theorem Rough.adjust (s : Bounds a c k n) (h : Rough a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=1)
    (l : 3*a+1<x) (u : x≤4*a) (p : P x)
    (q : cut a c P x y) (ly : 4*a<y)
    (e : pop (duo a c P x y) (4*a+2) (4*a+n+1)%2=0)
    (g : pop (duo a c P x y) (4*a+k+1) (5*a)%2=0) : Answer a c P x y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine ⟨p,q,close s ((h.take s l).take s (by omega)) ?_ e g ?_⟩
  · rw [popEq (Q:=CrestPass.hole a (cut a c P x)) (by
      intro z l u;unfold CrestPass.hole;exact not_congr (and_iff_left (by unfold D;omega))),
      ←toggle (by omega) u p c];omega
  refine maxTwo (i:=x-3*a) (j:=x-3*a) ?_
  intro z l u r
  by_cases v : z=x-3*a
  · exact .inl v
  exact False.elim (r ⟨⟨h.mid s _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)

theorem Rough.different (s : Bounds a c k n) (h : Rough a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=1)
    (l : 3*a+1<x) (u : x≤4*a)
    (v : pop (cut a c P x) (4*a+2) (4*a+n+1)%2=0 ∨
      pop (cut a c P x) (4*a+k+1) (5*a)%2=0) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  rintro ⟨p,b⟩
  have dis : pop (cut a c P x) (4*a+2) (4*a+n+1)%2=1 ∨
      pop (cut a c P x) (4*a+k+1) (5*a)%2=1 := by
    obtain ⟨i,l,u,q⟩:=h.gap
    by_cases m : x≤3*a+i
    · right
      rw [popEq (Q:=P)]
      · exact h.right
      intro z l u;apply and_iff_left_of_imp;intro t r
      unfold D at r;exact q (Islands.down s h.f t (by omega) (by unfold D;omega))
    left
    rw [popEq (Q:=P)]
    · exact h.left
    intro z l u;apply and_iff_left_of_imp;intro t r
    unfold D at r;exact q (Islands.down s h.f t (by omega) (by unfold D;omega))
  rcases dis with w|w
  · obtain ⟨y,l₁,u₁,t⟩:=popPoint (P:=cut a c P x) (l:=4*a+2) (r:=4*a+n+1) (by omega)
    refine (h.adjust s d l u p t (by omega) ?_ ?_).reject ⟨p,b⟩
    · have r:=popDrop (Q:=duo a c P x y) l₁ u₁ t
        (by intro z l u;apply and_congr_right;intro _;unfold D;omega)
      omega
    rw [popEq (Q:=cut a c P x) (by intro z l u;exact and_iff_left (by unfold D;omega))]
    omega
  obtain ⟨y,l₁,u₁,t⟩:=popPoint (P:=cut a c P x) (l:=4*a+k+1) (r:=5*a) (by omega)
  refine (h.adjust s d l u p t (by omega) ?_ ?_).reject ⟨p,b⟩
  · rw [popEq (Q:=cut a c P x) (by intro z l u;exact and_iff_left (by unfold D;omega))]
    omega
  have r:=popDrop (Q:=duo a c P x y) l₁ u₁ t
    (by intro z l u;apply and_congr_right;intro _;unfold D;omega)
  omega

#print axioms Rough.different
end Tides
end
end Screen.Coast.Narrow
