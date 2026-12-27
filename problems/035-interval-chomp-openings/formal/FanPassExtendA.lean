import FanPassWings
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem groundFar (s : Size a c) (g : Legal a c P) (t : P (a-1)) (p : P a)
    (n : ground a c P%2=0) (r : ∀ y, P y → rim a c 1 y) (f : far a c 1 P%2=0) :
    Lose a c P := by
  have := s.width; have := s.offset
  exact wings s g ⟨t,forceA s g p (by omega) (by unfold D;omega),.inr (.inl ⟨rfl,p,n⟩)⟩ r f

theorem endAll (s : Size a c) (k : i≤c-2) (r : rows a c i P) :
    ∀ z, cut a c P (a-c-1) z → z<a+i := by
  have := s.width; have := s.offset
  rintro z ⟨p,d⟩;have := r _ p;unfold D at d;omega

theorem extendedA (s : Size a c) (g : Legal a c P) (t : P (a-1))
    (j : 1≤i) (k : i≤c-2) (m : miss a c i P) (r : rows a c i P)
    (p : P a) (d : ¬P (2*a)) (l : low a i P%2=1)
    (f : far a c i P%2=0) (q : P x) (u : 0<x) (v : x<a-c) :
    Win a c (cut a c P x) := by
  have := s.width; have := s.offset
  have en := grMiss s (by omega) m
  have n : ground a c (cut a c P x)%2=1 := by have := grDrop q v;omega
  have tt := survives (a:=a) (c:=c) (x:=x) t (by omega) (by omega)
  have pp := survives (a:=a) (c:=c) (x:=x) p (by omega) (by omega)
  by_cases e : x=a-c-1
  · subst x
    exact oneGround s (step g _) tt (by omega) (fun _ h => .inl (endAll s k r _ h)) pp
      (fun h => d h.1) n
  have o := survives (a:=a) (c:=c) (x:=x) ((m (a-c-1) (by omega)).mpr (by omega)) (by omega)
    (by omega)
  by_cases high : i≤x
  · refine Play.pick o (one s (pair g _ _) (survives tt (by omega) (by omega))
      (i:=i) (by omega) (fun _ h => .inl (endAll s k (P:=cut a c P x)
        (fun _ a0 => r _ a0.1) _ h)) (survives pp (by omega) (by omega))
      (fun h => d h.1.1) (by have := grTwo q v o (by omega);unfold duo at this;omega) ?_ ?_)
    · unfold low
      rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]
      exact l
    unfold top
    rw [pop0 (by intro z lo _ h;have := endAll s k (P:=cut a c P x) (fun _ a0 => r _ a0.1) _ h;omega)]
  by_cases ex : x=1
  · subst x
    refine Play.pick o (singleton s (pair g _ _) (survives tt (by omega) (by omega))
      (survives pp (by omega) (by omega)) ?_ (by have := grTwo q v o (by omega);unfold duo at this;omega))
    intro z h
    have := endAll s k (P:=cut a c P 1) (fun _ a0 => r _ a0.1) _ h
    have w := h.1.2;unfold D at w;omega
  have oneA := survives (a:=a) (c:=c) (x:=x) ((m 1 (by omega)).mpr (by omega)) (by omega)
    (by omega)
  refine Play.pick oneA (groundFar s (pair g _ _) (survives tt (by omega) (by omega))
    (survives pp (by omega) (by omega)) (by have := grTwo q v oneA (by omega);unfold duo at this;omega) ?_ ?_)
  · rintro z ⟨⟨hz,_⟩,dy⟩
    have ne : z≠2*a := fun e => d (e ▸ hz)
    have := r _ hz;unfold D at dy;unfold rim;omega
  unfold far
  rw [popAdd (j:=2*a+1-c+i) _ (by omega) (by omega),
    pop0 (r:=2*a+1-c+i) (by
      intro z lo hi h
      have := r _ h.1.1;omega),Nat.zero_add]
  rw [popEq (Q:=P) (by
    intro z lo hi;exact ⟨fun h => h.1.1,fun h => ⟨⟨h,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
  exact f
#print axioms extendedA
end
end Rim.Fans
