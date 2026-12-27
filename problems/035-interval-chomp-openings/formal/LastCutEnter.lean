import LastCutPlay
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

abbrev Initial (a c m : Nat) := Front a c (coast a (2*m) m) (10*m+1)

theorem current (h : Initial a c m P) : Current a c (2*m) m P :=
  ⟨h.1,fun _ u=>False.elim (by omega),h.2.2⟩

theorem filled (e : Edge a c m) (h : Initial a c m P) (l : a≤x) (u : x≤10*m) : P x :=
  h.2.1 x (by omega) (by unfold coast;have := e.eq;omega)

structure Opening (m r p y : Nat) : Prop where
  range : r≤2
  gap : 5*m+1≤p ∧ p%2=0 ∧ ((r=1 ∧ p=6*m) ∨ (r≠1 ∧ p≤6*m-2))
  color : r=2 ↔ p=6*m-2
  live : loose m r y
  bridge : p+m≤y ∧ y≤p+3*m

theorem Opening.enter (e : Edge a c m) (h : Initial a c m P) (o : Opening m r p y) :
    Pair a c m r p (duo a c P p y) := by
  have := e.eq; have :=e.small; have :=e.cm; have :=e.odd
  have := o.range;have :=o.gap;have :=o.color;have :=o.bridge
  have k:=o.live
  have fy:=Pair.freeEdge e o.range k
  have survive : ∀ z,loose m r z → cut a c P p z := by
    intro z g
    have :=Pair.freeEdge e o.range g
    exact ⟨filled e h (by omega) (by omega),by unfold D;omega⟩
  refine ⟨((current h).cutAt (Nat.zero_le p)).cutAt (Nat.zero_le y),o.range,o.gap,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun z u t=>⟨⟨h.2.1 _ (by omega) t,by unfold D;omega⟩,by unfold D;omega⟩
  · intro b q
    have :=q.1.2
    unfold D at this;omega
  · unfold loose at k
    exact fun z u t=>⟨⟨filled e h (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · unfold loose at k
    exact fun z u t=>⟨⟨filled e h (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z b
    have d:=b.1.2;have t:=b.2;unfold D at d t;omega
  · intro q v
    by_cases g : p<6*m-2+q
    · have d:=popDrop (Q:=duo a c P p y) (l:=a) (by omega) g
        (filled e h (by omega) (by omega)) (by
          intro z l u
          exact ⟨fun b=>⟨b.1.1,by have t:=b.1.2;unfold D at t;omega⟩,
            fun b=>⟨⟨b.1,by have :=b.2;unfold D;omega⟩,by unfold D;omega⟩⟩)
      have := popfull (P:=P) (l:=a) (r:=6*m-2+q) (fun z l u=>filled e h l (by omega))
      omega
    · rw [popfull (fun z l u=>⟨⟨filled e h l (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
      omega
  · have :=poolCount e o.range survive
    have :=Pair.single e o.range (survive _ k) k
    unfold duo;omega

end LastCut
end
end EvenG.LastFront
