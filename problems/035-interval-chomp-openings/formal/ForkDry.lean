import ForkDryA
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
open FifthHigh
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000


theorem Dry.loss (s : Bounds a c k m) (h : Dry a c k m i P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.lo;have :=h.hi
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,d⟩
  by_cases b : x≤3*a
  · exact Narrow.allLow s h.f ((h.q 0 (by omega)).mpr (by omega))
      ((h.q _ (by omega)).mpr (by omega)) ((h.q _ (by omega)).mpr (by omega))
      x b ⟨p,d⟩
  by_cases l : 4*a+1<x
  · rcases h.cap _ p l with q|q
    · exact (h.removeX s (by omega) (by omega) p).reject ⟨p,d⟩
    exact ((h.removeY s (by omega) p).flip (by unfold D;omega)).reject ⟨p,d⟩
  by_cases t : x=4*a+1
  · subst x;exact (h.removeX s (by omega) (by omega) p).reject ⟨p,d⟩
  by_cases g : x=4*a
  · subst x;exact h.a0 s ⟨p,d⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases q : j=1
  · subst j
    have y:=h.right;unfold ys at y
    obtain ⟨z,l,u,q⟩:=popPoint (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
    exact (h.removeY s (by omega) q).reject ⟨p,d⟩
  by_cases z : j=k+m
  · subst j;exact h.hm s ⟨p,d⟩
  by_cases e : ys a k (cut a c P (3*a+j))%2=0
  · exact (h.even s (by omega) (by omega) p e).reject ⟨p,d⟩
  exact h.middle s (by omega) (by omega) p (by omega) ⟨p,d⟩

theorem dry (s : Bounds a c k m) (f : Room a c (3*a) P) (l : 3≤i) (u : i≤m)
    (q : ∀ z, z≤a → (P (3*a+z) ↔ z≠i)) (one : P (4*a+1))
    (cap : ∀ z, P z → 4*a+1<z → (4*a+3≤z ∧ z<4*a+i) ∨ (4*a+k+i<z ∧ z≤5*a))
    (left : pop P (4*a+1) (4*a+i)%2=1) (right : pop P (4*a+k+i+1) (5*a+1)%2=1)
    (no : ¬P (5*a)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine Dry.loss (i:=i) s ⟨f,l,u,q,one,?_,left,?_⟩
  · intro z p g;have :=cap _ p g;have : z≠5*a:=fun e=>no (e ▸ p);omega
  rw [grow _ (by omega),bit0 no] at right
  unfold ys
  rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),pop0 (r:=4*a+k+i+1)
    (by intro z b d p;have :=cap _ p (by omega);omega)]
  omega

#print axioms dry
end
end Screen.DuoPass.Middle
