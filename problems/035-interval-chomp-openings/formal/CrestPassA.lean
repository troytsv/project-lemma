import CrestPassAGuard
import CrestPassAPairs
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

open Incline

theorem fanLoss (sz : Size a c k n) (e : n%2=0) (l : 10≤n) (w : 3*n≤k+1)
    (h : Fan a c k n i P) : Loss a c off P := by
  have :=sz.sum;have :=sz.offset
  induction t : count P (5*a) using Nat.strongRecOn generalizing P i with
  | ind v ih =>
    have :=h.atI
    have recur {x y j} (px : P x) (py : P y) (b : x<5*a)
        (d : ¬D a c x y) (z : Fan a c k n j (duo a c P x y)) : Answer a c P x y := by
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) px
        (fun p=>p.1.2 (.inl rfl)) (5*a) b
      exact ⟨px,⟨py,d⟩,ih _ (t ▸ dec) z rfl⟩
    have reply {x y j} (u : Step k n i x y j) (p : P (3*a+x)) :
        Answer a c P (3*a+x) (3*a+y) := by
      obtain ⟨q,d,g⟩:=pairQ sz e (by omega) h u p
      unfold Step at u
      exact recur p q (by omega) d g
    have partner {x} (o : x%2=1) (p : P (4*a+x)) :
        Answer a c P (4*a+x) (4*a+(x+1)) := by
      obtain ⟨q,d,g⟩:=pairA sz h o p
      exact recur p q (by have :=h.bound _ p;omega) d g
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨y,p,d⟩
    by_cases v : y≤3*a
    · exact guardA sz e l w h v ⟨p,d⟩
    by_cases b : 4*a≤y
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le b
      have :=h.bound x p
      by_cases o : x%2=1
      · exact (partner o p).reject ⟨p,d⟩
      obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
      have h' := partner (x:=r) (by omega) ((h.paired r (by omega)).mpr p)
      exact (h'.flip (by unfold D;omega)).reject ⟨p,d⟩
    obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤y)
    by_cases z : x=1
    · subst x
      have q : P (3*a+2) := (h.q _ (.inl (by omega)) (by omega)).mpr (by omega)
      exact ((instant sz e (by omega) h (by unfold Safe Zone;omega) q).flip
        (by unfold D;omega)).reject ⟨p,d⟩
    by_cases edge : x=n-1
    · subst x
      exact (reply (.inl ⟨rfl,rfl,rfl⟩) p).reject ⟨p,d⟩
    by_cases last : x=n
    · subst x
      exact ((reply (.inl ⟨rfl,rfl,rfl⟩) (h.link.mp p)).flip (by unfold D;omega)).reject ⟨p,d⟩
    have miss : x≠n+1 := by intro t;rw [t] at p;exact h.miss p
    by_cases high : x=k+n
    · subst x
      exact (instant sz e (by omega) h (.inl ⟨h.top.mp p,.inl rfl⟩) p).reject ⟨p,d⟩
    by_cases easy : Safe k n i x
    · exact (instant sz e (by omega) h easy p).reject ⟨p,d⟩
    exact (reply (y:=k+n) (j:=x) (by unfold Safe Zone at easy;unfold Step;omega) p).reject ⟨p,d⟩

theorem shortA (s : Size a c k n) (e : n%2=0) (l : 10≤n) (w : 3*n≤k+1)
    (f : Room a c (3*a) P) (q : ∀ t, t<a → (P (3*a+t) ↔ t≠n+1))
    (u : ∀ t, P (4*a+t) ↔ 1≤t ∧ t≤n) : Loss a c off P := by
  have :=s.sum;have :=s.offset
  apply fanLoss s e l w (i:=k+n)
  refine ⟨f,by omega,?_,?_,?_,?_,fun t p=>(u t).mp p,?_⟩
  · intro t z b; unfold Zone at z; rw [q t (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega),q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  intro t o; rw [u,u];omega

#print axioms fanLoss
#print axioms shortA
end
end Current.Wide.Arch.CrestPass
