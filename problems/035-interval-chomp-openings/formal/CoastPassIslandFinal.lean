import CoastPassIslandEven
import ZeroPassLift
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace Islands
variable {l u r' : Nat}

theorem Odd.after (sz : Bounds a c k n) (h : Odd a c k n P)
    (l : 3*a+1<x) (u' : x≤4*a)
    (e : pop (cut a c P x) (4*a+2) (4*a+n+1)%2=1)
    (g : pop (cut a c P x) (4*a+k+1) (5*a)%2=1) :
    3*a+2<x ∧ Odd a c k n (cut a c P x) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  obtain ⟨i,b,t,u,p,q⟩:=h.headX
  obtain ⟨y,lo,hi,r⟩:=popPoint (show pop (cut a c P x) (4*a+2) (4*a+n+1)≠0 by omega)
  have k : 4*a+i≤y := by
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤y)
    have : i≤z := Nat.le_of_not_gt (fun t=>q z (by omega) t r.1)
    omega
  have :=r.2;unfold D at this
  exact ⟨by omega,⟨h.take sz l,⟨i,b,t,u,⟨p,by unfold D;omega⟩,fun _ l u p=>q _ l u p.1⟩,e,g⟩⟩

theorem Odd.loss (sz : Bounds a c k n) (lift : NoX a c k n) (h : Odd a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (m : edge a k n P) : Loss a c off P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind b ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,g⟩
    by_cases l : x≤3*a
    · exact allLow sz h.f h.q0 h.q1 (h.mid sz _ (by omega) (by omega)) x l ⟨p,g⟩
    by_cases b : x=3*a+1
    · subst x;exact h.first sz d m ⟨p,g⟩
    rcases h.cap x p with u|u|u
    · by_cases ex : pop (cut a c P x) (4*a+2) (4*a+n+1)%2=0
      · exact h.evenX sz d (by omega) u ex ⟨p,g⟩
      have xl : 3*a+2<x := by
        by_cases c : x=3*a+2
        · exact False.elim (ex (by rw [pop0 (by intro z l u p;exact p.2 (by unfold D;omega))]))
        omega
      by_cases ey : pop (cut a c P x) (4*a+k+1) (5*a)%2=0
      · exact h.evenY sz lift d xl u ey ⟨p,g⟩
      have w:=(h.after sz (by omega : 3*a+1<x) u (by omega) (by omega)).2
      have eq:=toggle (by omega) u p c
      obtain ⟨y,r,b,q,v,f⟩:=w.play sz (by omega)
      have eq':=toggle (by omega) b q c
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      apply (recursion.mp g).2
      refine ⟨y,q,ih _ (t ▸ dec) v (by omega) ?_ rfl⟩
      rcases f with f|f
      · exact .inl f
      exact .inr (fun t l u=>down sz v.f f (by omega) (by unfold D;omega))
    · obtain ⟨y,b,t,q⟩:=popPoint (show pop P (4*a+k+1) (5*a)≠0 by have :=h.right;omega)
      exact (recursion.mp g).2 ⟨y,⟨q,by unfold D;omega⟩,h.exchange sz lift d u.1 u.2 p b t q⟩
    obtain ⟨y,b,t,q⟩:=popPoint (show pop P (4*a+2) (4*a+n+1)≠0 by have :=h.left;omega)
    have e:=h.exchange sz lift d b (by omega) q u.1 u.2 p
    rw [swapped] at e
    exact (recursion.mp g).2 ⟨y,⟨q,by unfold D;omega⟩,e⟩
end Islands

theorem bothOdd (s : Bounds a c k n) (lift : NoX a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (cap : ∀ y, P y → segment a k n y)
    (gap : ∃ i, 2≤i ∧ i≤n ∧ ¬P (3*a+i))
    (headX : ∃ i, 2≤i ∧ i≤n ∧ i%2=0 ∧ P (4*a+i) ∧ ∀ r, 2≤r → r<i → ¬P (4*a+r))
    (left : pop P (4*a+2) (4*a+n+1)%2=1) (right : pop P (4*a+k+1) (5*a)%2=1)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (endpoints : (P (4*a) ↔ P (3*a+k+n)) ∨ ∀ t,1≤t → t≤n → P (3*a+(k+t))) :
    Loss a c off P :=
  Islands.Odd.loss s lift ⟨⟨f,q0,q1,cap,gap⟩,headX,left,right⟩ d endpoints

theorem bothOddBound (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (cap : ∀ y, P y → segment a k n y)
    (gap : ∃ i, 2≤i ∧ i≤n ∧ ¬P (3*a+i))
    (headX : ∃ i, 2≤i ∧ i≤n ∧ i%2=0 ∧ P (4*a+i) ∧ ∀ r, 2≤r → r<i → ¬P (4*a+r))
    (left : pop P (4*a+2) (4*a+n+1)%2=1) (right : pop P (4*a+k+1) (5*a)%2=1)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (endpoints : (P (4*a) ↔ P (3*a+k+n)) ∨ ∀ t,1≤t → t≤n → P (3*a+(k+t))) :
    Loss a c off P :=
  bothOdd s (Screen.DuoPass.FifthHigh.pureY s) f q0 q1 cap gap headX left right d endpoints
#print axioms bothOddBound
end
end Screen.Coast.Narrow
