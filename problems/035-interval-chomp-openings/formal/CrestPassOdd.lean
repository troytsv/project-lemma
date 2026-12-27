import CrestPassRailAim
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast


structure Odd (a c k : Nat) (P : Board) : Prop extends Rail a c k P where
  absent : ¬P (3*a+2)
  parQ : hs a P%2=1
  parY : ys a k P%2=1

theorem Odd.tipExit (s : Bounds a c k m) (g : EvenY a c k m)
    (h : Odd a c k P) : ¬goodAt a c off P (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have j : ys a k (cut a c P (3*a+(m+1)))=0 := by
    apply pop0
    intro x l u p;exact p.2 (by unfold D;omega)
  have r := h.toRail.aim s g h.parQ h.parY h.absent (by omega : 2≤m+1)
    (by omega) (h.toRail.mid s h.parY _ (by omega) (by omega)) (by rw [j])
  exact (r.flip (by unfold D;omega)).reject

theorem Odd.progress (s : Bounds a c k m) (h : Odd a c k P)
    (l : 2≤i) (u : i<a) (p : P (3*a+i)) (e : ys a k (cut a c P (3*a+i))%2=1) :
    ∃ j, cut a c P (3*a+i) (3*a+j) ∧ Odd a c k (duo a c P (3*a+i) (3*a+j)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=cut a c P (3*a+i)
  have r : Rail a c k R:=h.toRail.trim s (by omega) (by omega) (.inl (by omega))
  have t : hs a R%2=0 := by
    unfold R;rw [h.toRail.holes s (by omega) u p];have :=h.parQ;omega
  obtain ⟨j,v,d,w⟩:=neutral s r t e (fun z=>h.absent z.1)
  unfold Active at d
  refine ⟨_,v,r.trim s (by omega) (by omega) (.inl (by omega)),fun z=>h.absent z.1.1,?_,w⟩
  change hs a (cut a c R (3*a+j))%2=1
  rw [r.holes s (by omega) (by omega) v];omega

theorem Odd.loss (s : Bounds a c k m) (g : EvenY a c k m)
    (t : Last a c k m) (h : Odd a c k P) (z : Night a k m P) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    have pair (x) (p : P x) (l : 4*a+k<x) : Answer a c P (3*a+1) x := by
      have f:=h.toRail.after s h.parQ h.parY h.absent l p
      have u : x<5*a:=by have :=h.top _ p (by omega);omega
      have j : x≠4*a+k+1 := by
        intro e;subst x;exact h.absent (h.toRail.link s p (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega))
      exact ⟨h.q1,⟨p,by unfold D;omega⟩,dark s t f (fun p=>z p.1.1)⟩
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    by_cases l : x≤3*a
    · exact Narrow.allLow s h.f h.q0 h.q1 (h.toRail.mid s h.parY _ (by omega) (by omega))
        x l ⟨p,d⟩
    by_cases w : 4*a≤x
    · rcases h.top _ p w with rfl|⟨a',b⟩
      · exact h.tipExit s g ⟨p,d⟩
      exact ((pair _ p a').flip (by unfold D;omega)).reject ⟨p,d⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases a' : i=1
    · subst i
      have e:=h.parY;unfold ys at e
      obtain ⟨y,l,u,q⟩:=popPoint (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
      exact (pair _ q (by omega)).reject ⟨p,d⟩
    by_cases f : ys a k (cut a c P (3*a+i))%2=0
    · exact (h.toRail.aim s g h.parQ h.parY h.absent (by omega) (by omega) p f).reject ⟨p,d⟩
    obtain ⟨j,q,r⟩:=h.progress s (by omega) (by omega) p (by omega)
    have dec:=size_down (Q:=duo a c P (3*a+i) (3*a+j)) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    exact (Interval.recursion.mp d).2 ⟨_,q,ih _ (n ▸ dec) r (fun p=>z p.1.1) rfl⟩

#print axioms Odd.loss

end
end Screen.DuoPass.FifthHigh
