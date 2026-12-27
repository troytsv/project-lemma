import CTwinsLoss
namespace Current.Hook
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}


open Fan
def compact (a p z : Nat) :=
   (z<2*p+6 ∧ z≠p+2) ∨ (a-3≤z ∧ z<a+p+2) ∨ (2*a-1≤z ∧ z<2*a+p+2 ∧ z≠2*a+p-1)

def front (a p : Nat) := duo a (p+4) (EvenCut.freeGame a (p+4)) (p+2) (2*a+p-1)
def bound (a p : Nat) := a+4-2*(p+4)

theorem regionEq (lo : 4≤p) (wide : 4*p+14≤a) :
    front a p z ↔ (z<bound a p ∧ z≠p+2) ∨
    (a-3≤z ∧ z<a+p+2) ∨ (2*a-1≤z ∧ z<2*a+p+2 ∧ z≠2*a+p-1) := by
  unfold front bound duo cut D EvenCut.freeGame hole
  omega

theorem drop (lo : 4≤p) (wide : 4*p+14≤a) (ea : a%2=0) :
    Twins a p (2*p+5) (bound a p) (front a p) (compact a p) := by
  constructor
  · omega
  · unfold bound;omega
  · intro z h; rw [regionEq lo wide]; unfold zone bound at h;unfold bound compact;omega
  · have f : pop (front a p) (2*p+5) (bound a p)=bound a p-(2*p+5) := by
      apply popfull
      intro z h k
      exact (regionEq lo wide).mpr (.inl ⟨k,by omega⟩)
    have s : pop (compact a p) (2*p+5) (bound a p)=1 := by
      refine popSingle (x:=2*p+5) (by omega) (by unfold bound;omega) 
        (.inl ⟨by omega,by omega⟩) ?_
      intro z l r b
      unfold bound at r;unfold compact at b; omega
    rw [f,s]; unfold bound; omega
  · intro i j z l r e v
    rw [regionEq lo wide] at v
    unfold zone bound at l r e
    unfold bound at v
    unfold D;omega
  · intro i z _ _ _ _
    exact ⟨2*p+5,⟨by omega,by unfold bound;omega⟩,
      (regionEq lo wide).mpr (.inl ⟨by unfold bound;omega,by omega⟩),.inl ⟨by omega,by omega⟩⟩

theorem toCompact (lo : 4≤p) (wide : 4*p+14≤a) (ea : a%2=0) :
    EvenCut.afterTwo a (p+4) (p+2) (2*a+p-1) ↔
      Loss a (p+4) (EvenCut.earlier a (p+4)) (compact a p) := by
  apply (drop lo wide ea).eq (n:=2*a+p+2)
  · intro z e; rw [regionEq lo wide] at e; unfold bound at e; omega
  intro z e;unfold compact at e;omega
#print axioms toCompact

end
end Current.Hook
