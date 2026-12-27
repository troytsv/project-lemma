import CrestPassShearChart
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k m i j x y z u v n t r b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
namespace Shear

variable (s : Bounds a c k m) (h : Chart a c k m i j P)
include s h

theorem Chart.plain
    (q:∀ z,2≤z→z≤m→(P (3*a+z) ↔ z≠i ∧ z≠j))
    (g:∀ z,1≤z→z≤m→(P (3*a+(k+z)) ↔ z≠m)) : Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.u;have :=h.iu
  have w:=h.weight (t:=m-2) (by omega) m (by omega) (by omega)
    (fun z l u=>by rw [q _ l (by omega)];omega) (fun z l u=>(g _ l (by omega)).mpr (by omega))
  rw [ite_eq_right (by omega)] at w
  refine h.spell s ?_
  intro n e
  have top : joint a k P m=Profile.first:=h.word s (by omega) (by omega)
    (iff_of_true ((q _ (by omega) (by omega)).mpr (by omega)) rfl)
    (iff_of_false (by rw [g _ (by omega) (by omega)];omega) (by decide))
  have hi(z)(l:m-2≤z)(u:z<m):joint a k P z=solid:=h.word s (by omega) (by omega)
    (iff_of_true ((q _ (by omega) (by omega)).mpr (by omega)) rfl)
    (iff_of_true ((g _ (by omega) (by omega)).mpr (by omega)) rfl)
  rw [top,hi _ (by omega) (by omega),hi _ (by omega) (by omega)]
  apply loop _ (h.one s) (fun j l u=>h.small s l (by omega) ((g _ (by omega) (by omega)).mpr (by omega)))
  rw [show 3+2*n=m-2-1 by omega,w];decide +kernel

theorem Chart.mode
    (l:j<t) (u:t≤m-2) (v:t-1≤r) (d:j<r)
    (q:∀ z,2≤z→z<t→(P (3*a+z) ↔ z≠i ∧ z≠j ∧ z≠r))
    (g:∀ z,1≤z→z<t→P (3*a+(k+z)))
    (hi:∀ z,t<z→z<m→joint a k P z=solid)
    (alt : (r=m ∧ joint a k P m=Profile.pair ∧
      (joint a k P t=Profile.first ∨ t%2=0 ∧ joint a k P t=behindH)) ∨
      (r=t-1 ∧ joint a k P m=Profile.first ∧ t%2=0 ∧ joint a k P t=Profile.first)) :
    Loss a c off P:=by
  have :=h.l
  have w:=h.weight l r v d q g
  have c (z)(l:2≤z)(u:z<t):joint a k P z∈chars:=h.small s l (by omega) (g _ (by omega) u)
  refine h.spell s ?_
  intro n e
  rw [hi (m-1) (by omega) (by omega)]
  by_cases b:t=m-2
  · apply loop _ (h.one s) (fun z l u=>c _ l (by omega))
    rw [show 3+2*n=t-1 by omega,w,←b]
    rcases alt with ⟨g,m',p|p⟩|⟨g,m',_,p⟩
    · rw [ite_eq_right (by omega),m',p];decide +kernel
    · rw [ite_eq_right (by omega),m',p.2];decide +kernel
    rw [ite_eq_left g,m',p];decide +kernel
  rw [hi (m-2) (by omega) (by omega)]
  apply extend _ (h.one s) (by omega:4≤t) (by omega) c (fun z l u=>hi _ l (by omega))
  rcases alt with ⟨d,u,z⟩|⟨d,u,z⟩
  · rw [w,ite_eq_right (by omega),u]
    exact .inl ⟨by decide +kernel,by decide,z⟩
  rw [w,ite_eq_left d,u]
  exact .inr ⟨by decide +kernel,by decide,z⟩

theorem Chart.corner (e:i=2)
    (q:∀ z,2≤z→z≤m→(P (3*a+z) ↔ z≠i ∧ z≠j ∧ z≠m))
    (g:∀ z,1≤z→z≤m→(P (3*a+(k+z)) ↔ z<m-1)) : Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u
  apply h.spell s
  intro n b
  have m₀:joint a k P m=Profile.pair:=h.word s (by omega) (by omega)
    (iff_of_false (by rw [q _ (by omega) (by omega)];omega) (by decide))
    (iff_of_false (by rw [g _ (by omega) (by omega)];omega) (by decide))
  have m₁:joint a k P (m-1)=Profile.first:=h.word s (by omega) (by omega)
    (iff_of_true ((q _ (by omega) (by omega)).mpr (by omega)) rfl)
    (iff_of_false (by rw [g _ (by omega) (by omega)];omega) (by decide))
  have high (z)(l:2≤z)(u:z≤m-2)(v:z≠2)(w:z≠j):joint a k P z=solid:=
    h.word s (by omega) (by omega) (iff_of_true ((q _ (by omega) (by omega)).mpr (by omega)) rfl)
      (iff_of_true ((g _ (by omega) (by omega)).mpr (by omega)) rfl)
  have low (z)(d:z=2 ∨ z=j):joint a k P z=behindH:=
    h.word s (by omega) (by omega) (iff_of_false (by rw [q _ (by omega) (by omega)];omega) (by decide))
      (iff_of_true ((g _ (by omega) (by omega)).mpr (by omega)) rfl)
  rw [m₀,m₁,high _ (by omega) (by omega) (by omega) (by omega),
      show openAt Profile.pair Profile.first solid 7=206 by decide +kernel]
  apply marked _ (h.one s) (low _ (.inl rfl)) _ h.l (by omega)
  intro z l u;split
  · exact low _ (.inr (by omega))
  exact high _ (by omega) (by omega) (by omega) (by omega)

#print axioms Chart.mode
#print axioms Chart.plain
#print axioms Chart.corner

end Shear
end
end Screen.DuoPass.FifthHigh
