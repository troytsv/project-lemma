import GapPassFrontTip
import CoastPassThird
import CoastPassMiddle
namespace Screen.Coast.Wing
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open CrestPass Narrow Narrow.Shore
namespace Front
variable {u b q : Nat}


def bounds (n t u : Nat) := (n-2≤u ∧ u<n ∧ t=n+1) ∨ (t=n ∨ t=n-2) ∧ u=t

structure Sheet (a c k n t u : Nat) (P : Board) : Prop extends Lower a c P where
  range : bounds n t u
  xy : ∀ z,4*a<z →
    (P z ↔ 4*a+3≤z ∧ z≤4*a+k+t ∧ z≠4*a+u ∧ z≠4*a+k+u+1)
  e : pop P (4*a+2) (5*a+1)%2=0

theorem countSlot {l r : Nat} (g : l≤b) (h : b≤t) (d : t≤r)
    (m : ∀ z, l≤z → z<r → (P z ↔ b≤z ∧ z<t ∧ z≠x)) :
    pop P l r + (if b≤x ∧ x<t then 1 else 0) = t-b := by
  split
  next z =>
    let Q : Board:=fun z=>b≤z ∧ z<t
    have e:=popDrop (Q:=P) (by omega : l≤x) (by omega : x<r) (show Q x from z)
      (by intro y i j;rw [m y i j];unfold Q;omega)
    rw [e]
    exact Tandem.stripCount Q g h d (by intros;rfl)
  next z =>
    rw [Nat.add_zero]
    exact Tandem.stripCount P g h d (by intro y i j;rw [m y i j];omega)

theorem Sheet.side (s : Bounds a c k n) (h : Sheet a c k n t u P)
    (l : 2≤j) (w : j≤n) :
    pop P (4*a+2) (4*a+j)%2=0 ∨ pop P (4*a+k+j+1) (5*a+1)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.range;unfold bounds at this
  by_cases z : j<3
  · left;rw [pop0 (by intro z b e;rw [h.xy z (by omega)];omega)]
  by_cases e : t<j
  · right;rw [pop0 (by intro z b e;rw [h.xy z (by omega)];omega)]
  have dl:=countSlot (P:=P) (x:=4*a+u) (by omega : 4*a+2≤4*a+3)
    (by omega : 4*a+3≤4*a+j) (Nat.le_refl _) (by intro y b v;rw [h.xy y (by omega)];omega)
  have dr:=countSlot (P:=P) (x:=4*a+k+u+1) (Nat.le_refl (4*a+k+j+1))
    (by omega : 4*a+k+j+1≤4*a+k+t+1) (by omega : 4*a+k+t+1≤5*a+1)
    (by intro y b v;rw [h.xy y (by omega)];omega)
  split at dl <;> split at dr <;>omega

theorem Sheet.four (s : Bounds a c k n) (h : Sheet a c k n t u P) :
    Answer a c P (4*a+4) (3*a+(t-1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.range;unfold bounds at this
  have p:=(h.xy (4*a+4) (by omega)).mpr (by omega)
  have z:=h.q (3*a+(t-1)) (by omega) (by omega)
  let R:=duo a c P (4*a+4) (3*a+(t-1))
  have top (z) (l:4*a<z) : R z ↔
      z=4*a+3 ∨ 4*a+5≤z ∧ z<4*a+(t-1) ∧ z≠4*a+u ∨ z=4*a+k+t := by
    unfold R duo cut D;rw [h.xy z l];omega
  have d:=toggle (a:=a) (by omega) (by omega) z c
  have opening:=h.opening
  unfold Narrow.even at opening
  refine ⟨p,⟨z,by unfold D;omega⟩,GapPass.Solo.Single.loss (P:=R) s (i:=3) (t:=t)
    ⟨CrestPass.kept s.toSize h.f (by omega) (by omega),by omega,rfl,by omega,by omega,
      (top _ (by omega)).mpr (by omega),(top _ (by omega)).mpr (by omega),?_,?_,?_,?_⟩
    ⟨t-1,by omega,by omega,fun p=>p.2 (.inl rfl)⟩⟩
  · intro z p;by_cases b:z≤4*a
    · exact .inl b
    have :=(top z (by omega)).mp p;omega
  · rw [Gap.add R (by omega : 4*a+2≤4*a+5) (by omega),
      popSingle (x:=4*a+3) (by omega) (by omega) ((top _ (by omega)).mpr (by omega))
        (by intro z l u p;have :=(top _ (by omega)).mp p;omega)]
    have r:=countSlot (P:=R) (x:=4*a+u) (Nat.le_refl (4*a+5))
      (by omega : 4*a+5≤4*a+(t-1)) (by omega : 4*a+(t-1)≤4*a+n+1)
      (by intro y b v;rw [top _ (by omega)];omega)
    split at r <;>omega
  · rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+(t-1))))]
    · omega
    intro z l u
    exact not_congr ⟨fun p=>⟨p.1.1,p.2⟩,fun p=>⟨⟨p.1,by unfold D;omega⟩,p.2⟩⟩
  intro _
  apply iff_of_true <;> exact ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩

#print axioms Sheet.four
#print axioms Sheet.side
end Front
end
end Screen.Coast.Wing
