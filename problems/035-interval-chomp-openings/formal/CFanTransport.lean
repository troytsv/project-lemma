import CFanShrink
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

theorem twinLong (lo : 4≤p) (w : 4*p+14≤a) (t : u≤p) (even : a%2=0) :
    Twins a p (top p) (upper a p) (long a p u v) (short a p u (foldL a p v)) := by
  refine ⟨by unfold top;omega, by unfold upper;omega,
    fun _ e=>sameShort lo w t e,twinSize lo w t even,?_,?_⟩
  · intro i j z l r n h
    have b := limitLong w t h
    unfold upper at b
    unfold zone top upper at l r n
    unfold D
    omega
  intro i z l n h d
  have b := limitLong w t h
  have m := h.1.2
  have nv : ¬zone (top p) (upper a p) v := by
    intro g
    unfold zone top upper at l n g
    unfold upper at b
    unfold D at d m
    omega
  refine ⟨top p,⟨Nat.le_refl _,by unfold top upper;omega⟩,?_⟩
  unfold zone at nv
  rw [foldL,ite_eq_right nv]
  unfold top upper at nv
  unfold long short duo cut ground EvenCut.freeGame hole D top
  omega

theorem shrink (size : p=4+2*n) (w : 4*p+14≤a) (even : a%2=0) (t : u≤p) :
    Loss a (p+4) (EvenCut.earlier a (p+4)) (long a p u v) ↔
      accepts (word a p n) 3 (short a p u (foldL a p v)) := by
  rw [judge size (shortLegal (by omega) w t)]
  refine (twinLong (by omega) w t even).eq (n:=2*a+p) ?_ ?_
  · intro z e
    have k := limitLong w t e
    unfold upper at k
    omega
  intro z e
  have b := e.1.1
  unfold ground at b
  omega
#print axioms shrink

end
end Current.Fan
