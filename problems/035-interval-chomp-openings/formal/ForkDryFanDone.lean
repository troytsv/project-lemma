import ForkDryFanThird
namespace Screen.DuoPass.FifthHigh.Third
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000



variable (s : Bounds a c k m) (h : Gaps a c k m j P)
include s h

theorem Gaps.solid (l:j<x) (u:x≤k+m-2) :
    ¬goodAt a c off P (3*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  refine FanFifth.WideSplit.high s ⟨h.f,by omega,by omega,?_,?_,?_,?_,?_,?_⟩ (by omega) (by omega)
  · intro z v;unfold FanFifth.mark;omega
  · intro z v w;unfold FanFifth.mark;omega
  · rw [popSingle (P:=FanFifth.mark 3) (x:=3) (l:=2) (r:=k+m-2) (by omega) (by omega) rfl (fun _ _ _ r=>r)]
  · intro z v;rw [h.q _ (by omega),and_iff_left (h.a0 s)];unfold FanFifth.mark;omega
  · intro z v;by_cases t:z=0
    · omega
    have:=h.cap _ v (by omega);omega
  simpa only [h.l] using h.left

theorem Gaps.loss (d: Slant.Last a c k m) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,z⟩
    by_cases u : x≤3*a
    · exact Narrow.allLow s h.f ((h.q 0 (by omega)).mpr (by omega))
        ((h.q 1 (by omega)).mpr (by omega)) ((h.q _ (by omega)).mpr (by omega))
        x u ⟨p,z⟩
    by_cases l : 4*a<x
    · obtain ⟨y,q,w⟩:=h.high s l p
      have :=h.cap _ p l
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact (Interval.recursion.mp z).2 ⟨_,q,ih _ (n ▸ dec) w rfl⟩
    by_cases b:x=4*a
    · subst x;exact (h.drop s).reject ⟨p,z⟩
    by_cases e:x=4*a-2
    · subst x;exact h.edge s (Shear.fromLast s d) ⟨p,z⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    have r:=(h.q i (by omega)).mp p
    by_cases t : j<i
    · exact h.solid s t (by omega) ⟨p,z⟩
    by_cases i1:i=1
    · subst i;exact ((h.one s d (i:=2) (by omega) (by omega)).flip
        (by unfold D;omega)).reject ⟨p,z⟩
    exact (h.one s d (by omega) (by omega)).reject ⟨p,z⟩


#print axioms Gaps.loss
end
end Screen.DuoPass.FifthHigh.Third

namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch Screen.Coast FifthHigh
variable {a c k m i : Nat} {P:Board}

theorem splitAll0 (s:Bounds a c k m) (d:Slant.Last a c k m)
    (f:Room a c (3*a) P) (l:3≤i) (u:i≤m-3)
    (q:∀ z,z≤a→(P (3*a+z) ↔ z≠i ∧ z≠k+m))
    (stop:∀ z,P (4*a+z) → z<i ∨ k+i<z ∧ z<k+m)
    (left:pop P (4*a+1) (4*a+i)%2=0)
    (right:pop P (4*a+k+i+1) (4*a+k+m)%2=0) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have cap (z) (h:P z) (b:4*a<z) : z<4*a+i ∨ 4*a+k+i<z ∧ z<5*a-1 := by
    obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
    have:=stop _ h;omega
  rw [show 4*a+k+m=5*a-1 by omega] at right
  by_cases t:i=3
  · exact Third.Gaps.loss (j:=i) s ⟨t,u,f,q,cap,left,right⟩ d
  exact Shear.Gaps.loss (j:=i) s ⟨by omega,u,f,q,cap,left,right⟩ (Shear.fromLast s d)

#print axioms splitAll0
end Screen.DuoPass.FanFifth
