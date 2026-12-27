import FanPassTipData
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem EvenTip.attack (s : Size a c) (h : EvenTip a c i v P) (g : Legal a c P)
    (q : P x) (l : 0<x) (k : x<a-c) : Win a c (cut a c P x) := by
  have := s.width;have := s.offset;have := h.size;have := h.b.1;have := h.b.2.1
  have t := survives (a:=a) (c:=c) (x:=x) h.t (by omega) (by omega)
  have p := survives (a:=a) (c:=c) (x:=x) h.p (by omega) (by omega)
  have e := grMiss s (by omega) h.m
  have n : ground a c (cut a c P x)%2=1 := by have := grDrop q k;omega
  have a1 := (h.m 1 (by omega)).mpr (by omega)
  have key := (h.m (a-c-1) (by omega)).mpr (by omega)
  have a1win (ne : x≠1) : cut a c P x 1 := survives a1 (by omega) (by omega)
  have mid (y) (r : P y) (e : ¬D a c 1 y) :
      y≤a ∨ 2*a+1-c+i≤y ∧ y<2*a-1 ∨ y=2*a := by
    have := h.r y r;unfold D at e;omega
  by_cases ow : x≠1 ∧ far a c i (cut a c P x)%2=1
  · have xv := h.b.clear s ow.2 k
    have w := a1win ow.1
    have b : last a c i (duo a c P x 1) v := h.b.double
      ⟨⟨h.b.2.2.1,by unfold D;omega⟩,by unfold D;omega⟩
    have high (y) (u : duo a c P x 1 y) := mid y u.1.1 u.2
    refine Play.pick w (oddTrail s (pair g _ _)
      (fun y u => by have := high _ u;omega)
      (survives t (by omega) (by omega)) (survives p (by omega) (by omega))
      (by have := grDrop (a:=a) (c:=c) w (by omega);omega) (gone _ _ _ _) ?_
      (v:=v) ⟨by omega,b.2⟩ h.e ?_)
    · unfold far
      rw [popAdd _ (j:=2*a+1-c+i) (by omega) (by omega),
        pop0 (r:=2*a+1-c+i) (by intro y l k p;have := high _ p;omega),Nat.zero_add,
        popEq (Q:=cut a c P x) (by
          intro y l k;exact ⟨fun p => p.1,fun p => ⟨p,by unfold D;omega⟩⟩)]
      exact ow.2
    exact iff_of_true ⟨⟨h.d,by unfold D;omega⟩,by unfold D;omega⟩
      (by intro p;have := high _ p;omega)
  by_cases big : x=a-c-1
  · have w := a1win (by omega)
    refine Play.pick w (singleton s (pair g _ _) (survives t (by omega) (by omega))
      (survives p (by omega) (by omega)) ?_ (by have := grDrop (a:=a) (c:=c) w (by omega);omega))
    intro y r
    have := mid _ r.1.1 r.2;have := r.1.2;unfold D at this;omega
  have w := survives (a:=a) (c:=c) (x:=x) key (by omega) (by omega)
  have short (y) (q : duo a c P x (a-c-1) y) :=
    endAll s (i:=i) (P:=cut a c P x) (by omega) (fun _ h0 => h.r _ h0.1) y q
  refine Play.pick w (one s (pair g _ _) (survives t (by omega) (by omega)) (i:=i)
    (by omega) (fun _ q => .inl (short _ q)) (survives p (by omega) (by omega))
    (by intro q;have := short _ q;omega) (by have := grDrop (a:=a) (c:=c) w (by omega);omega)
    ?_ (by unfold Fans.top;rw [pop0 (by intro z _ _ h;have := short _ h;omega)]))
  unfold Fans.low;rw [cPop (by omega) (by omega)]
  by_cases x1 : x=1
  · subst x
    rw [popSingle (x:=a) (by omega) (by omega) p (by
      intro y _ _ z;have := z.2;unfold D at this;omega)]
  have ge : i≤x := by
    by_cases ex : i≤x
    · exact ex
    exact False.elim (ow ⟨x1,by
      unfold far
      rw [popEq (Q:=P) (by intro z _ _;exact ⟨fun p => p.1,fun p => ⟨p,by unfold D;omega⟩⟩)]
      exact h.f⟩)
  rw [cPop (by omega) (by omega)]
  exact h.low
#print axioms EvenTip.attack
end
end Rim.Fans
