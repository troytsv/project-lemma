import ArchQuayReturn
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Quay
open Profile CapeRead Relay
set_option maxHeartbeats 1500000
theorem Tips.loss (s : Size a c k n) (o : n%2=1) (v : n<k) (f : Foundation a c k n)
    (g : Portable a c k n) (h : Tips a c k n P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  induction u : pop P (3*a+k+3) (4*a) using Nat.strongRecOn generalizing P with
  | ind z ih =>
    refine .all id ?_
    intro x p
    have b:=h.limit x p
    by_cases e : x≤2*a ∨ 2*a+n+2≤x ∧ x≤3*a
    · exact restrictLow s g h e p
    by_cases d : x=2*a+1
    · subst x
      have j:=h.low s o
      exact .pick j.2.1 j.2.2
    by_cases r : x<3*a
    · have :=(h.Drow x (by omega) r).mp p
      have j:=h.middle s o v f (x:=x) (by omega) (by omega)
      exact .pick j.2.1 j.2.2
    by_cases w : x<3*a+k+3
    · have :=(h.Qrow x (by omega) w).mp p
      rw [show x=3*a+1 by omega]
      have j:=h.q s g
      exact .pick j.2.1 j.2.2
    by_cases m : 4*a≤x
    · have j:=tipsA s g h
      by_cases d : x=4*a
      · rw [d];exact .pick j.2.1 j.2.2
      rw [show x=4*a+1 by omega]
      have v₁:=j.flip (by unfold D;omega)
      exact .pick v₁.2.1 v₁.2.2
    obtain ⟨y,l₁,u₁,q₁,d₁⟩:=popOther (by omega : 3*a+k+3≤x) (by omega : x<4*a) p h.parity
    obtain ⟨w₁,m₁⟩:=h.remove s (by omega) (by omega) p l₁ u₁ q₁ d₁
    refine .pick (x:=y) ⟨q₁,by unfold D;omega⟩ ?_
    exact ih _ (u ▸ m₁) w₁ rfl

theorem high (s : Size a c k n) (o : n%2=1) (v : n<k) (f : Foundation a c k n)
    (g : Portable a c k n) (h : Room a c b P) (u : 4*a+1<b) (l : 3≤i) (r : i≤n) :
    Answer a c P (3*a+k+i) (2*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.odd
  let Q:=duo a c P (3*a+k+i) (2*a+2)
  have p (y) (d : 2*a≤y) (e : y≤4*a+1) :
      Q y ↔ y≠2*a+2 ∧ y≠3*a+k+i ∧ (y<3*a+2 ∨ 3*a+k+3≤y) := by
    unfold Q duo cut D
    rw [and_iff_right (h.haveAt _ d (by omega))];omega
  refine h.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
    (Tips.loss s o v f g (P:=Q) ?_)
  refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),?_,?_,?_,
    (p _ (by omega) (by omega)).mpr (by omega),(p _ (by omega) (by omega)).mpr (by omega),?_⟩
  · intro y e;exact Nat.le_of_not_gt fun w=>e.2 (by unfold D;omega)
  · intro y d e;rw [p y d (by omega)];omega
  · intro y d e;rw [p y (by omega) (by omega)];omega
  have z:=popDrop (P:=fun _=>True) (Q:=Q) (by omega : 3*a+k+3≤3*a+k+i)
    (by omega : 3*a+k+i<4*a) trivial (by intro y d e;rw [true_and,p y (by omega) (by omega)];omega)
  rw [popfull (fun _ _ _=>trivial)] at z;omega
#print axioms Tips.loss
#print axioms high
end Quay
end
end Current.Wide.Arch

