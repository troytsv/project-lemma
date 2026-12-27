import ArchGateMove
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
theorem hinge (s : Size a c k n) (o : n%2=1) (u : 2*n≤k+1) (h : Frame a c k n P) :
    goodAt a c off P (4*a-1) ↔ even a k P := by
  have :=s.sum;have :=s.offset;have :=s.big
  have g:P (4*a-1):=by
    rw [show 4*a-1=3*a+k+n by omega,h.mask n (by omega) (by omega)];omega
  let Q:=cut a c P (4*a-1)
  have z:Ridge a c k n Q:=by
    refine ⟨⟨⟨h.toReady.keep s (by omega),fun y l t=>⟨h.haveAt _ l t,by unfold D;omega⟩⟩,
      h.width,?_,?_⟩,.inl ⟨rfl,rfl,.inl ⟨rfl,.inr rfl⟩⟩,?_⟩
    · intro i l v;unfold Q cut;rw [and_iff_left (by unfold D;omega),h.line i l v]
    · intro i l v;unfold Q cut;rw [and_iff_left (by unfold D;omega),h.layer i l v]
    intro i l v;unfold Q cut D;rw [h.mask i l v];omega
  have a₁:v a k Q=v a k P:=by
    apply popEq;intro i d t;exact and_iff_left (by unfold lo at d;unfold hi at t;unfold D;omega)
  have a₂:w a k Q=w a k P:=by
    apply popEq;intro i d t;exact and_iff_left (by unfold lo at d;unfold hi at t;unfold D;omega)
  rw [goodAt,and_iff_right g,ridgeLaw s o u z]
  unfold even;rw [a₁,a₂]

theorem frameLaw (s : Size a c k n) (o : n%2=1) (u : 2*n≤k+1) (h : Frame a c k n P) :
    Loss a c off P ↔ key a k P := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  refine decideLayer (F:=Frame a c k n) (k:=k)
    (fun _ z _ l=>z.top s l) (by intro Q z x p;have :=z.region s p;omega) ?_ ?_ h
  · intro Q z b
    obtain ⟨t,d⟩:=stable s z b
    refine ⟨?_,d⟩
    intro x v
    by_cases l:x=4*a-1
    · rw [l,hinge s o u z];exact t
    exact frameEarly s o u z (by unfold lo at v;omega) l
  intro Q z b
  by_cases e:even a k Q
  · exact .inl ⟨4*a-1,by unfold lo;omega,(hinge s o u z).mpr e⟩
  exact .inr (approach s o z b e)
#print axioms hinge
#print axioms frameLaw
end Gate
end
end Current.Wide.Arch

