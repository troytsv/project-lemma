import CrossMatch
import GapPassFrontCount
namespace Screen.Coast.Cross
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
theorem flat (s:Bounds a c k n) (f:Room a c (4*a+1) P) (lx:3*a<x) (ux:x<4*a-1) (ly:3*a<y) (uy:y<4*a-1)
    (ne:x≠y) (li:1≤i) (ui:i≤n+2)
    (wall:∀ z, 4*a<z → (¬D a c x z ∧ ¬D a c y z ↔ z<4*a+i))
    (ev:pop P (4*a+1) (4*a+i)%2=0) : Answer a c P x y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have g₁:Room a c (3*a) P:=⟨f.toReady,fun z l u=>f.haveAt z l (by omega)⟩
  let R:=duo a c P x y
  have g(z)(l:3*a≤z)(u:z≤4*a)(b:z≠x)(d:z≠y) : R z:=
    ⟨⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have high(z)(l:4*a<z):R z ↔ P z ∧ z<4*a+i:=by
    unfold R duo cut;rw [and_assoc];apply and_congr_right;intro p;exact wall _ l
  have d:Narrow.even a P:=by
    unfold Narrow.even;rw [pop0 (by intro z l u b;exact b (f.haveAt _ (by omega) (by omega)))]
  have e:Narrow.even a R:=Narrow.two lx (by omega) ly (by omega)
    (f.haveAt _ (by omega) (by omega)) (f.haveAt _ (by omega) (by omega)) ne d c
  have f₂:Room a c (3*a) R:=CrestPass.kept s.toSize g₁ (by omega) (by omega)
  have sync : R (4*a) ↔ R (3*a+k+n) := by
    apply iff_of_true <;> exact g _ (by omega) (by omega) (by omega) (by omega)
  have few:pop (CrestPass.hole a R) (n+1) (k+1)≤2:=by
    apply maxTwo (i:=x-3*a) (j:=y-3*a)
    intro z l u p;apply Classical.byContradiction;intro h
    exact p (g _ (by omega) (by omega) (by omega) (by omega))
  have v:=g (3*a) (by omega) (by omega) (by omega) (by omega)
  apply f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  by_cases g₀:i=1
  · exact Narrow.bare s f₂ v (fun z q=>Nat.le_of_not_gt fun l=>by have :=(high z l).mp q;omega)
      (.inr sync) e few
  have neq : 3*a+1≠x ∧ 3*a+1≠y := by
    have :=wall (4*a+1) (by omega);unfold D at this;omega
  refine wideMatch s f₂ v (g _ (by omega) (by omega) neq.1 neq.2) sync ?_ ?_ e (Narrow.stock s few)
  · intro z q;by_cases l:4*a<z
    · have :=(high z l).mp q;omega
    omega
  rw [popRestrict (P:=P) (t:=4*a+i) (by omega) (by intro z l u;exact high _ (by omega))]
  exact ev


theorem early (s : Bounds a c k n) (f:Room a c (4*a+1) P) (l:1≤j) (u:j≤n)
    (e:pop P (4*a+1) (4*a+j)%2=0) : Answer a c P (3*a+j) (3*a+(n+j)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  exact flat s f (by omega) (by omega) (by omega) (by omega) (by omega) l (by omega)
    (by intro z v;unfold D;omega) e
#print axioms early
end
end Screen.Coast.Cross
