import DuoPassTipCount
namespace Screen.DuoPass.Opening
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

namespace Tip

theorem finish (s : Bounds a c k m) (il : 4≤i) (iu : i≤m-2)
    (l : 4*a+2≤x) (u : 4*a+2≤y) (ne : x≠y) (d : x≠4*a+i) (e : y≠4*a+i)
    (v : x≤5*a ↔ y≤5*a) (fix : y≠4*a+2) (fix' : x=4*a+2 → y=5*a-m+i) :
    Loss a c off (duo a c (floor a c i) x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c (floor a c i) x y
  have h:=good s il iu
  have low (z) (l : 3*a≤z) (u : z≤4*a) : R z := ⟨⟨h.q _ l u,by unfold D;omega⟩,by unfold D;omega⟩
  have lower : Narrow.Shore.Lower a c R :=
    ⟨kept s.toSize h.f (by omega) (by omega),low,fun _ p=>h.cap _ p.1.1⟩
  have q (z) (b : 4*a+2≤z) (t : z≤5*a) : R z ↔ z≠4*a+i ∧ z≠x ∧ z≠y := by
    unfold R duo cut D
    rw [eq s (by omega) t];omega
  have p:=total s il iu q l u ne d e v
  by_cases b:x=4*a+2
  · specialize fix' b;subst x;subst y
    refine lower.aligned s ⟨4*a+m+1,by omega,by omega,(q _ (by omega) (by omega)).mpr (by omega)⟩ p (align s il iu q)
  refine mirror s lower ?_ p
  intro z l _ _ t
  by_cases b':z=2
  · omega
  exact False.elim (t 2 (by omega) (by omega) ((q _ (by omega) (by omega)).mpr (by omega)))

theorem returns (s : Bounds a c k m) (il : 4≤i) (iu : i≤m-2)
    (x) (l : 4*a<x) (p : frame a c i x) :
    Loss a c off (clip (6*a) (duo a c (frame a c i) x (tipMove a m i x))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have w:=p.1
  unfold tip at w
  have shape : clip (6*a) (duo a c (frame a c i) x (tipMove a m i x)) =
      duo a c (floor a c i) x (tipMove a m i x) := by
    funext z;apply propext
    unfold floor duo cut clip
    constructor
    · rintro ⟨⟨⟨q,b⟩,v⟩,u⟩
      have g:=q.1;unfold tip at g
      refine ⟨⟨⟨q,?_⟩,b⟩,v⟩
      unfold D at b v;unfold tipMove at v
      repeat' split at v
      all_goals omega
    rintro ⟨⟨⟨q,u⟩,b⟩,v⟩
    exact ⟨⟨⟨q,b⟩,v⟩,by omega⟩
  rw [shape]
  apply finish s il iu
  all_goals try unfold tipMove
  all_goals repeat' split
  all_goals omega

theorem top (s : Bounds a c k m) (il : 4≤i) (iu : i≤m-2) :
    Lower a c m (upon a c (tip a i)) (tipMove a m i) :=
  ⟨exits s il iu,fun x l p _=>returns s il iu x l p⟩

#print axioms top
end Tip
end
end Screen.DuoPass.Opening
