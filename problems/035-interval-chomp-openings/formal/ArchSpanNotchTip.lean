import ArchSpanNotch
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Notch.pair (s : Data a c k n) (h : Notch a c k P)
    (l : lo a k+a+k+3≤x) (d : x<lo a k+2*a) :
    Answer a c P x (lo a k+2*a+1) := by
  have :=s.ranges
  have p:=(h.allY _ (by omega : lo a k+a≤x)).mpr (.inr (.inl ⟨l,d⟩))
  have q:P (lo a k+2*a+1):=(h.allY _ (by omega)).mpr (.inr (.inr rfl))
  refine ⟨p,⟨q,by unfold D;omega⟩,?_⟩
  have y (j) (l:hi a+a≤j) : duo a c P x (lo a k+2*a+1) j ↔
      lo a k+a+k+3≤j ∧ j<lo a k+2*a ∧ j≠x:=by
    rw [duo_eq,h.allY _ (by omega)];unfold Gone D;omega
  apply Wing.loss s
  refine wingFrom (x:=lo a k+2) (z:=lo a k+2) s
    (shared2 s h.toRoom (by omega) (by omega)) (by omega) (by omega) ?_
    (by omega) (Nat.le_refl _) (by omega) Iff.rfl ?_ ?_ ?_
  · intro i u w;rw [below2 (by omega) (by omega)];exact h.allX i u w
  · intro i u w;rw [below2 (by omega) (by omega),h.allY _ (by omega)];omega
  · intro i l z;have :=(y _ l).mp z;omega
  constructor
  · have :=cutCount (by omega : hi a+a≤lo a k+a+k+3) (Nat.le_refl _) l d (fun j u _=>y j u)
    omega
  rw [pop0 (fun i u _ p=>by have :=(y i (by omega)).mp p;omega)]
#print axioms Notch.pair
end Span
end
end Current.Wide.Arch

