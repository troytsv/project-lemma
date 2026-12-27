import TiltNestLoss
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Croft
open UpperShelf
open Screen.Coast
variable {a c k m n r i j h g l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



theorem initial (s : Bounds a c k m) (f : Room a c (3*a) P) (l : 3≤g) (u : g+2≤h) (w : h≤m-2)
    (e : g%2=1) (o : h%2=0) (width : b=1 ∨ b=3) (clear : b+2≤g)
    (q : ∀ z,z≤a → (P (3*a+z) ↔ (z=0 ∨ b<z ∧ z≠g) ∧ z≠k+h ∧ z≠k+m))
    (cap : ∀ z,P z → 4*a<z → 4*a+k+g<z ∧ z<4*a+k+h)
    (ev : ys a k P%2=0) : Answer a c P (3*a-1) (3*a-2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R := duo a c P (3*a-1) (3*a-2)
  have eq (z) (v : z≤a) :
      R (3*a+z) ↔ (z=0 ∨ b<z ∧ z≠g) ∧ z≠k+h ∧ z≤k+(m-2) := by
    simp only [R,duo,cut,D,q _ v];omega
  have high (i) (v : 1≤i) (y : i≤m) : R (3*a+k+i) ↔ i≠h ∧ i≤m-2 := by
    rw [Nat.add_assoc,eq _ (by omega)];omega
  apply f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  unfold R at eq high
  apply Garden.loss (b:=b) (g:=g) (h:=h) (t:=m-2) s
  refine ⟨l,u,w,by omega,o,by omega,e,width,clear,
    (f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),?_,?_,?_,?_,?_,?_,?_⟩
  · intro z v;simp only [duo,cut,D,f.haveAt (2*a+z) (by omega) (by omega),true_and];omega
  · intro z v;rw [eq _ (by omega)];omega
  · intro i v y;rw [high i v (by omega)];omega
  · intro i v y;rw [high i (by omega) y];omega
  · intro i v y d;rw [high i (by omega) (by omega),high (i-1) (by omega) (by omega)];omega
  · intro z p v
    by_cases y : 4*a<z
    · exact cap _ p.1.1 y
    exact False.elim (p.1.2 (by unfold D;omega))
  have same : ys a k R=ys a k P := by
    apply popEq;intro z y v
    exact ⟨fun p=>p.1.1,fun p=>by have :=cap _ p (by omega);exact ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  exact same.symm ▸ ev
#print axioms initial

end Croft
end
end Screen.DuoPass.FifthHigh

