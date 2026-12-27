import CrestPassNoneLow
namespace Screen.Coast
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k m i j x y z b : Nat} {P Q : Board}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
namespace Slack
variable (s : Bounds a c k m) (B : Frame a c k m P)
include s B

theorem interior (l:3*a+m<x) (u:x<4*a-1) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let y:=if x≤3*a+k then 3*a+1 else 3*a+(m+1)
  have d : x≤3*a+k ∧ y=3*a+1 ∨ 3*a+k<x ∧ y=3*a+(m+1) := by
    unfold y;split <;> omega
  let R:=duo a c P x y
  have f:Room a c (3*a) R:=CrestPass.kept s.toSize (startRoom B) (by omega) (by omega)
  have g(z)(l:3*a≤z)(u:z≤4*a)(h:z≠x)(i:z≠y) : R z :=
    ⟨⟨B.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have sync : R (4*a) ↔ R (3*a+k+m) := by
    apply iff_of_true <;> exact g _ (by omega) (by omega) (by omega) (by omega)
  have v:=g (3*a) (by omega) (by omega) (by omega) (by omega)
  have even : Narrow.even a P:=by
    unfold Narrow.even;rw [pop0 (by intro z l u p;exact p (B.f.haveAt _ (by omega) (by omega)))]
  have ev:Narrow.even a R:=Narrow.two (by omega) (by omega) (by omega) (by omega)
    (B.f.haveAt _ (by omega) (by omega)) (B.f.haveAt _ (by omega) (by omega)) (by omega) even c
  have few:pop (CrestPass.hole a R) (m+1) (k+1)≤2:=by
    apply maxTwo (i:=x-3*a) (j:=y-3*a)
    intro z l u p;apply Classical.byContradiction;intro h
    exact p (g _ (by omega) (by omega) (by omega) (by omega))
  suffices answer: Loss a c off R from
    (B.f.pairOn (x:=x) (y:=y) (by omega) (by omega) (by omega) (by omega)
      (by unfold D;omega) answer).reject
  rcases d with ⟨b,h⟩|⟨b,h⟩
  · refine Narrow.bare s f v ?_ (.inr sync) ev few
    intro z p;have t:=p.1.2;have w:=p.2;unfold D at t w
    have :z≠5*a:=by intro o;subst z;exact B.zero p.1.1
    omega
  refine Narrow.xMatch s f v (g _ (by omega) (by omega) (by omega) (by omega))
    sync ?_ ?_ ev few
  · intro z p;have t:=p.1.2;have w:=p.2;unfold D at t w
    have :=B.cap _ p.1.1;omega
  rw [popfull (by intro z l u
                  exact ⟨⟨(B.row _ (by omega) (by omega)).mpr (by omega),
                    by unfold D;omega⟩,by unfold D;omega⟩)]
  omega

theorem lower (x) (u:x≤4*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have full(z) (l:4*a<z) (u:z≤4*a+m) : P z:=(B.row _ (by omega) (by omega)).mpr (by omega)
  by_cases low:x≤3*a
  · exact CoastPass.initial s.toSize s.e B.f (by omega) low
  by_cases hi:4*a-1≤x
  · exact lastX s B.f (fun t l u=>full _ (by omega) (by omega)) B.cap x hi u
  by_cases v:3*a+m<x
  · exact interior s B v (by omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
  by_cases d:i=2
  · subst i;exact (firstPair s B).reject
  by_cases e:i%2=0
  · exact (evenP s B (by omega) (by omega) e).reject
  exact fun p=>pOdd s B.f (fun z q=>by have :=B.cap z q;omega)
    (fun z l u=>full _ l (by omega)) (by omega) (by omega) (by omega) p.2

#print axioms interior
#print axioms lower

end Slack
end
end Screen.Coast
