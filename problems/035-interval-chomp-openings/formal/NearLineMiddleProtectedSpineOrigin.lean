import NearLineMiddleProtectedSpineTip
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Tail.highCount (s : Size a c) (u : Tail a c h r P) (l : x<c-1) :
    H a c P x+1=c-1-x := by
  have := s.width;have := s.offset;have := u.limits s
  have eq : k a c=a+1-c := rfl
  have w := cutCount (x:=2*a-1) (l:=a+k a c+x) (r:=2*a) (P:=P) (by omega) (by omega)
    (by intro z l h;rw [u.rowB s (by omega) h];omega)
  unfold H;omega

theorem Tail.startCount (s : Size a c) (u : Tail a c h r P) (v : x≤h) : U a P x=x := by
  have := s.width;have := s.offset;have := u.limits s
  unfold U;rw [popfull (by intro z l d;exact (u.rowB s l (by omega)).mpr (by omega))];omega

theorem tailB0 (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Tail a c h r P) : ¬Loss a c off (cut a c P a) := by
  have := s.width;have := s.offset;have := s.even;have := u.limits s
  have eq : k a c=a+1-c := rfl
  have p := (u.rowB s (z:=a) (by omega) (by omega)).mpr (by omega)
  have n : MinB a (cut a c P a) 1 := ⟨survives ((u.row _ (by omega)).mpr (by omega))
    (by omega) (by omega),fun _ v w=>w.2 (.inl (by omega))⟩
  by_cases v : h=c-3
  · let Q := duo a c P a (2*a+k a c+r)
    have b : ∀ z, Q z → z<2*a := by
      intro z w;have := u.roof _ w.1.1;have t := w.1.2;have y := w.2;unfold D at t y;omega
    have f := duoFrame u.toFrame (x:=a) (y:=2*a+k a c+r) (by omega) (by omega)
    apply done (show cut a c P a (2*a+k a c+r) from ⟨u.far,by unfold D;omega⟩)
    refine (pure s ll hl f b).mpr ⟨?_,classify s ll hl f ?_ ?_⟩
    · have g := u.oddB s
      have x : above a (cut a c P a)+1=above a P := dPop (by omega) (by omega) (by omega) p
      unfold above duo;rw [cPop (by omega) (by omega)];unfold above at *;omega
    · rintro x l ⟨o,t,⟨_,i,g,_⟩|⟨z,_⟩⟩
      · have y := u.highCount s l
        unfold H duo at t;rw [cPop (by omega) (by omega),cPop (by omega) (by omega)] at t
        unfold H at y
        have j : x≤h := by omega
        have a' := u.startCount s j
        unfold U duo at o;rw [cPop (by omega) (by omega)] at o
        have := dPop (a:=a) (c:=c) (l:=a) (r:=a+x) (by omega) (by omega) (by omega) p
        unfold U at a';omega
      exact (Nat.lt_irrefl _ (b _ z))
    intro y _ t;apply t.middle (c-1) (by omega) (by unfold d;omega)
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((u.row _ (by omega)).mpr (by omega))
  have j := u.highCount s (x:=c-3) (by omega)
  have g := cutCount (x:=a+h) (l:=a) (r:=a+(c-3)) (P:=P) (by omega) (by omega)
    (by intro z l t;rw [u.rowB s l (by omega)];omega)
  have y := dPop (a:=a) (c:=c) (l:=a) (r:=a+(c-3)) (by omega) (by omega) (by omega) p
  intro loss
  exact (recursion.mp loss).2 ⟨c-3,(ll _ (u.toFrame.keep (by omega)) _ (by omega)).mpr
    ⟨by unfold U;omega,by unfold H at *;rw [cPop (by omega) (by omega)];omega,
      .inl ⟨pop0 (by intro z l v w;have := w.2;unfold D at this;omega),1,by omega,n,rfl⟩⟩⟩

#print axioms tailB0
end
end NearPass.SpineBand
