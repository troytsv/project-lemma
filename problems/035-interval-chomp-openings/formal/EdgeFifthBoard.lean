import EdgeFifthGuard
import EdgeFifthSync
import DuoPassFifth
namespace Screen.DuoPass.EdgeFifth
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i u v x y : Nat} {P : Board}
set_option maxHeartbeats 1200000

/-- Only the parity of the surviving positive A strip is used. -/
theorem strip (s : Params a c r m) (h : 10≤m) (l : 3*m≤r)
    (f : hold a c P) (lo : 1≤i) (hi : i≤m) (p : pop P (4*a+1) (4*a+i)%2=0) :
    Loss a c off (clip (5*a) (duo a c P (3*a+i) (3*a+m+2))) := by
  have := s.cm;have := s.length;have := s.even;have := s.em
  let k := a-c
  have kt : c+k=a := by unfold k;omega
  have sz : Size a c k m := ⟨by omega,by omega,by omega,by omega,by omega⟩
  let R := clip (5*a) (duo a c P (3*a+i) (3*a+m+2))
  change Loss a c off R
  have fr := frontRoom sz.region (by omega) (shorten f (by omega : 4*a+1≤5*a))
  have base : Room a c (3*a) (clip (5*a) P) :=
    ⟨fr.toReady,fun x l u=>fr.haveAt x l (by omega)⟩
  have ok : Room a c (3*a) R := by
    have eq : R=duo a c (clip (5*a) P) (3*a+i) (3*a+m+2) := by
      funext z;apply propext
      exact ⟨fun h=>⟨⟨⟨h.1.1.1,h.2⟩,h.1.1.2⟩,h.1.2⟩,fun h=>⟨⟨⟨h.1.1.1,h.1.2⟩,h.2⟩,h.1.1.2⟩⟩
    rw [eq]
    exact CrestPass.kept sz base (by omega) (by omega)
  have q (z) (v : z<a) : R (3*a+z) ↔ z≠i ∧ z≠m+2 := by
    have g := (fr.haveAt (3*a+z) (by omega) (by omega)).1
    simp only [R,clip,duo,cut,D,g,true_and];omega
  have cap (z) (v : R z) : z<4*a+i := by
    have :=v.1.1.2;have :=v.1.2;have :=v.2
    unfold D at *;omega
  have apex : R (4*a) := ⟨⟨⟨(fr.haveAt _ (by omega) (by omega)).1,
      by unfold D;omega⟩,by unfold D;omega⟩,by omega⟩
  have top := (q (k+m) (by omega)).mpr (by omega)
  by_cases t : i=1
  · refine Current.Wide.Arch.EdgeFifth.landing (x:=1) (i:=i) (j:=m+2) sz s.em
      (by omega) (by omega) (by omega) (by omega) (by omega) ok
      ((q 0 (by omega)).mpr (by omega)) (by intro t;have :=(q 1 (by omega)).mp t;omega)
      (by intro y e;have :=cap y e;omega) (iff_of_true apex top) ?_ (.inl ⟨t,rfl⟩)
    intro y g b
    rw [CrestPass.hole,q y (by omega)];omega
  refine Current.Wide.Arch.EdgeFifth.synced (i:=i) (j:=m+2) sz s.em (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (fun _ g w=>Current.Wide.Arch.EdgeFifth.guard sz s.em h (by omega) g (by omega) hi (.inl rfl) w)
    ok ?_ (fun y v=>by have :=cap _ v;omega) (iff_of_true apex top) ?_
  · intro z b
    rw [q z b]
    exact ⟨fun v=>⟨v.1,v.2,.inr top⟩,fun v=>⟨v.1,v.2.1⟩⟩
  rw [Rim.popAdd _ (j:=4*a+i) (by omega) (by omega),
    pop0 (by intro y lo _ v;have :=cap y v;omega : ∀ y, 4*a+i≤y → y<4*a+k+2 → ¬R y),
    Nat.add_zero,popEq (Q:=P)]
  · exact p
  exact fun y g v=>⟨fun u=>u.1.1.1,fun u=>⟨⟨⟨u,by unfold D;omega⟩,by unfold D;omega⟩,by omega⟩⟩
#print axioms strip
end
end Screen.DuoPass.EdgeFifth
