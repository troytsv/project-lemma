import GapPassSingleExit
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass
variable {g b u v : Nat}

theorem singleLoss (s : Bounds a c k n) (p : Single a c k n g r b P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t : count P (5*a) using Nat.strongRecOn generalizing P b with
  | ind v ih =>
    have :=p.bound;have :=p.ev
    have go {x y} (d : Rope g r k n x y) (z : P (3*a+x)) : Answer a c P (3*a+x) (3*a+y) := by
      have h : 2≤x ∧ x<y ∧ y≤a:=by unfold Rope at d;omega
      have dec := size_down (Q:=duo a c P (3*a+x) (3*a+y)) (fun _ p=>p.1.1) z
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact ⟨z,⟨(p.ropes _ _ d).mp z,by unfold D;omega⟩,ih _ (t ▸ dec) (Single.step s p d z) rfl⟩
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,l,d⟩
    by_cases q:x≤3*a
    · exact Narrow.allLow s p.f p.q0 p.q1 (p.band _ (by omega) (by omega)) x q ⟨l,d⟩
    by_cases q':x=3*a+1
    · subst x;exact (Single.wing s p).reject ⟨l,d⟩
    by_cases u:4*a<x
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤x)
      rcases (p.top _ (by omega)).mp l with w|rfl
      · exact ((Single.leave (j:=n+1) s p (by omega) (by omega) (by omega) w (.inr rfl)).flip
          (by unfold D;omega)).reject ⟨l,d⟩
      exact ((Single.wing s p).flip (by unfold D;omega)).reject ⟨l,d⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    rcases Single.partition s p (by omega) (by omega) l with ⟨h,w⟩|⟨y,g⟩|⟨y,g⟩
    · exact (Single.leave (i:=1) s p h w (by omega) (by omega) (.inl rfl)).reject ⟨l,d⟩
    · exact (go g l).reject ⟨l,d⟩
    have h : 2≤y ∧ y<j ∧ j≤a:=by unfold Rope at g;omega
    exact ((go g ((p.ropes _ _ g).mpr l)).flip (by unfold D;omega)).reject ⟨l,d⟩

theorem singleton (s : Bounds a c k n) (f : Room a c (3*a) P)
    (l : 2≤g) (u : g<r) (w : r+2≤n) (o : g%2=0) (e : r%2=0)
    (q : ∀ j, j≤a → (P (3*a+j) ↔ j≠g ∧ j≠r ∧ j≠k+r+2))
    (hi : ∀ j, 1≤j → (P (4*a+j) ↔ j<g ∨ j=k+r+1)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine singleLoss (g:=g) (r:=r) (b:=g) s ⟨f,by omega,by omega,
    (q 0 (by omega)).mpr (by omega),(q 1 (by omega)).mpr (by omega),
    mt (q _ (by omega)).mp (by omega),mt (q _ (by omega)).mp (by omega),
    mt (q _ (by omega)).mp (by omega),fun _ v t=>(q _ (by omega)).mpr (by omega),?_,?_,hi⟩
  · intro x y d
    have h:2≤x ∧ x<y ∧ y≤a:=by unfold Rope at d;omega
    rw [q x (by omega),q y (by omega)]; unfold Rope at d;omega
  rw [Rim.popAdd _ (j:=2) (by omega) (by omega),pop0 (r:=2) (by intro z h w j;exact j ((q _ (by omega)).mpr (by omega))),
    countThree (i:=g) (j:=r) (x:=k+r+2) l u (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro z v w;unfold CrestPass.hole;rw [q _ (by omega)];omega)]
#print axioms singleLoss
#print axioms singleton
end
end Screen.Coast.GapPass
