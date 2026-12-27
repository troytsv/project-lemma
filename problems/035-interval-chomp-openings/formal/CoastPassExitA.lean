import CoastPassLongPort
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


namespace Shore
variable {l m u : Nat}


theorem Lower.exitP (s : Bounds a c k n) (h : Lower a c P)
    (x) (l : 3*a<x) (u : x≤3*a+n)
    (g : ∀ z, 2≤z → z≤n → P (4*a+z) → (∀ r,2≤r → r<z → ¬P (4*a+r)) → z%2=0) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases v : x≤3*a+1
  · exact h.low s x v
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases w : pop P (4*a+2) (4*a+j)%2=0
  · exact (h.pass s (by omega) (by omega) (by omega : n<n+1) (by omega) (.inl rfl) w).reject
  obtain ⟨z,b,t,p,m⟩:=popMin (show pop P (4*a+2) (4*a+j)≠0 by omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
  have e :=g i (by omega) (by omega) p (fun _ l u=>m _ (by omega) (by omega))
  have low (z) (q:P z) (l:4*a<z) : 4*a+i≤z := by
    have :=h.cap _ q;exact Nat.le_of_not_gt (fun d=>m _ (by omega) d q)
  by_cases o : j%2=1
  · exact Port.use s ⟨h,by omega,by omega,o,⟨i,by omega,by omega,e,p,low⟩,by omega⟩
  by_cases tip : P (5*a)
  · by_cases r : j=n
    · subst j
      have b:=h.spur s (by omega : i+1<n) ⟨i,by omega,by omega,e,p,low⟩ (by
        rw [popSingle (by omega) (by omega) p]
        intro z l u q;have :=low z q (by omega);omega) tip
      exact (b.flip (by unfold D;omega)).reject
    exact (h.spur s (by omega : j<n) ⟨i,by omega,by omega,e,p,low⟩ (by omega) tip).reject
  by_cases r : pop P (4*a+k+j+1) (5*a)%2=0
  · exact h.evenTail s (by omega) (by omega) tip r
  exact h.interior s (by omega) (by omega) e (by omega) p low tip (by omega)

#print axioms Lower.exitA
#print axioms Lower.exitP

end Shore
end
end Screen.Coast.Narrow
