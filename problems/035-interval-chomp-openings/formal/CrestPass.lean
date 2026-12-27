import CrestPassPairs
import CoastPassGuard
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem pairedLoss (sz : Size a c k n) (ev : n%2=0) (l : 10≤n) (w : 3*n≤k+1)
    (h : Shape a c k n i j P) : Loss a c off P := by
  have :=sz.sum;have :=sz.offset
  induction t : count P (5*a) using Nat.strongRecOn generalizing P i j with
  | ind v ih =>
    have :=h.oi; have :=h.flag;have :=h.ij;have :=h.hi
    by_cases g : i=1
    · exact small sz ev (by omega) h g
    have recur {x y r s} (px : P x) (py : P y) (b : x<5*a)
        (d : ¬D a c x y) (z : Shape a c k n r s (duo a c P x y)) : Answer a c P x y := by
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) px
        (fun p=>p.1.2 (.inl rfl)) (5*a) b
      exact ⟨px,⟨py,d⟩,ih _ (t ▸ dec) z rfl⟩
    have top {x} (u : LowStep k n j x) (p : P (3*a+x)) :
        Answer a c P (3*a+x) (4*a) := by
      obtain ⟨q,d,_,_,v⟩:=clearTop sz (by omega) h u p
      unfold LowStep at u
      exact recur p q (by omega) d v
    have partner {x} (o : x%2=1) (p : P (4*a+x)) :
        Answer a c P (4*a+x) (4*a+(x+1)) := by
      obtain ⟨q,d,v⟩:=upperPair sz h o p
      exact recur p q (by have :=h.bound _ p;omega) d v
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨y,p,d⟩
    by_cases e : y≤3*a
    · exact CoastPass.guard sz ev l w h.f (by omega) h.hi h.oi h.flag h.q y e ⟨p,d⟩
    by_cases b : 4*a≤y
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le b
      by_cases z : x=0
      · subst x
        by_cases t : j=k+n
        · have r : P (3*a+(k+(n-1))) := (h.q _ (by omega)).mpr (by omega)
          exact ((top (.inr ⟨t,.inl rfl⟩) r).flip (by unfold D;omega)).reject ⟨p,d⟩
        exact ((top (.inl ⟨t,rfl⟩) ((h.same t).mp p)).flip (by unfold D;omega)).reject ⟨p,d⟩
      by_cases o : x%2=1
      · exact (partner o p).reject ⟨p,d⟩
      obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero z
      have h' := partner (x:=r) (by omega) ((h.paired r (by omega)).mpr p)
      exact (h'.flip (by unfold D;omega)).reject ⟨p,d⟩
    obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤y)
    by_cases z : x=1
    · subst x
      have q : P (3*a+2) := (h.q _ (by omega)).mpr (by omega)
      exact ((quick sz ev (by omega) h (by omega) (by omega) (by omega)
        (by unfold Easy;omega) q).flip (by unfold D;omega)).reject ⟨p,d⟩
    have px:=(h.q x (by omega)).mp p
    by_cases t : LowStep k n j x
    · exact (top t p).reject ⟨p,d⟩
    unfold LowStep at t
    exact (quick sz ev (by omega) h (by omega) (by omega) (by omega)
      (by unfold Easy; omega) p).reject ⟨p,d⟩

theorem short (s : Size a c k n) (e : n%2=0) (l : 10≤n) (w : 3*n≤k+1)
    (f : Room a c (3*a) P) (hi : i<n) (oi : i%2=1) (lo : k≤j) (up : j≤k+n)
    (flag : j=k ∨ i+1=n) (q : ∀ t, t<a → (P (3*a+t) ↔ t≠i ∧ t≠j))
    (u : ∀ t, P (4*a+t) ↔ t<i) : Loss a c off P := by
  have :=s.sum;have :=s.offset
  apply pairedLoss s e l w (i:=i) (j:=j)
  refine ⟨f,hi,oi,by omega,up,by omega,?_,fun t p=>(u t).mp p,?_,?_,?_⟩
  · intro t h
    rw [q t h,q _ (by omega)]
    omega
  · intro t h
    rw [u,u];omega
  · intro t
    rw [show 4*a=4*a+0 from rfl,u,q _ (by omega)];omega
  intro _
  exact (u 0).mpr (by omega)

#print axioms pairedLoss
#print axioms short
end
end Current.Wide.Arch.CrestPass
