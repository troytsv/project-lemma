import CrossBalance
namespace Screen.Coast.Narrow.Shore
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem Lower.oddOut (s : Bounds a c k n) (h : Lower a c P)
    (o : pop P (4*a+2) (5*a+1)%2=1) : ¬Loss a c off P := by
  intro r
  have :=((h.balance s).mp r).2
  omega

theorem Lower.mirror (s : Bounds a c k n) (h : Lower a c P) (guard : Shell.Guard a c k n)
    (g : ∀ z,2≤z → z≤n → P (4*a+z) → (∀r,2≤r → r<z → ¬P (4*a+r)) → z%2=0)
    (e : pop P (4*a+2) (5*a+1)%2=0) : Loss a c off P := by
  refine (h.balance s).mpr ⟨?_,e⟩
  intro x u
  by_cases l : x≤3*a+1
  · exact h.low s _ l
  by_cases v : x≤3*a+n
  · exact h.exitP s x (by omega) v g
  exact h.withGuard s guard x (by omega) u g

theorem Lower.aligned (s : Bounds a c k n) (h : Lower a c P)
    (mid : ∃ z,4*a+n<z ∧ z<4*a+k-2 ∧ P z) (e : pop P (4*a+2) (5*a+1)%2=0)
    (w : ∀ j,2≤j → j≤n → pop P (4*a+2) (4*a+j)%2=0 ∨ pop P (4*a+k+j+1) (5*a+1)%2=0) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  refine (h.balance s).mpr ⟨?_,e⟩
  intro x u
  by_cases l : x≤3*a+1
  · exact h.low s _ l
  by_cases v : 3*a+n<x
  · exact h.exitA s x v u mid
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  rcases w j (by omega) (by omega) with b|b
  · exact (h.pass s (by omega) (by omega) (by omega : n<n+1) (by omega) (.inl rfl) b).reject
  exact h.fromRight s (by omega) (by omega) b

#print axioms Lower.mirror
#print axioms Lower.aligned
#print axioms Lower.oddOut

end
end Screen.Coast.Narrow.Shore
