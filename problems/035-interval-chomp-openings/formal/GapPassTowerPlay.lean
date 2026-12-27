import GapPassTowerEven
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
variable {b : Nat}

theorem tower (s : Bounds a c k n) (h:LowCap a c k n)
    (p : Tower a c k n b P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t:count P (5*a) using Nat.strongRecOn generalizing P b with
  | ind v ih =>
    have :=p.idx
    have edge (m:P (4*a)) : Answer a c P (3*a+k+n) (4*a):=by
      have dec:=size_down (Q:=duo a c P (3*a+k+n) (4*a)) (fun _ p=>p.1.1) (p.sync.mp m)
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact ⟨p.sync.mp m,⟨m,by unfold D;omega⟩,ih _ (t ▸ dec) (Tower.edge s p m) rfl⟩
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,l,d⟩
    by_cases q:x≤3*a
    · exact Narrow.allLow s p.f p.q0 p.q1 (Tower.mid s p _ (by omega) (by omega)) x q ⟨l,d⟩
    by_cases w:4*a<x
    · rcases p.cap x w l with u|e
      · exact (Tower.tip s p w u).reject ⟨l,d⟩
      exact ((Tower.yPair s p h (by omega) (by omega) l).flip
        (by unfold D;omega)).reject ⟨l,d⟩
    by_cases e:x=4*a
    · subst x;exact ((edge l).flip (by unfold D;omega)).reject ⟨l,d⟩
    by_cases g:x=3*a+k+n
    · subst x;exact (edge (p.sync.mpr l)).reject ⟨l,d⟩
    by_cases j:x=3*a+1
    · subst x
      have :=p.e;unfold ys at this
      obtain ⟨y,l',u',v⟩:=popPoint (show pop P (4*a+k+1) (5*a)≠0 by omega)
      exact (Tower.yPair s p h (by omega) u' v).reject ⟨l,d⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    by_cases o:ys a k (cut a c P (3*a+i))%2=0
    · exact (Tower.toEven s p (by omega) (by omega) l o).reject ⟨l,d⟩
    obtain ⟨y,z,r⟩:=Tower.drop s p (by omega) (by omega) l (by omega)
    have dec:=size_down (Q:=duo a c P (3*a+i) y) (fun _ p=>p.1.1) l
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    exact (Interval.recursion.mp d).2 ⟨y,z,ih _ (t ▸ dec) r rfl⟩
#print axioms tower
end
end Screen.Coast.GapPass
