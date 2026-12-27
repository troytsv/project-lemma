import CoastPassLagLoss
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem lagOdd (s : Bounds a c k n) (f : Room a c (3*a) P) (l : 4≤i) (u : i+2≤n)
    (e : i%2=0) (d : 3≤j) (w : j<n) (o : j%2=1)
    (q : ∀ t, t<a → (P (3*a+t) ↔ t≠i ∧ t≠j))
    (top : ∀ t, P (4*a+t) ↔ t=0 ∨ 2≤t ∧ t<min i j ∨ k+max i j<t ∧ t<a ∨ t=a) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have q0 :=(q 0 (by omega)).mpr (by omega)
  have q1 :=(q 1 (by omega)).mpr (by omega)
  have a0 :=(top 0).mpr (.inl rfl)
  have mid (z) (l : n<z) (u : z≤k) : P (3*a+z) := (q z (by omega)).mpr (by omega)
  have b:=Tandem.debtTwo s (i:=i) (j:=j) (by omega) (by omega) (by omega) (by omega) (by omega) q a0
  by_cases y : j<i
  · refine Tandem.Strip.loss s (i:=i) (j:=j) (u:=j) (v:=i) (w:=n+2)
      ⟨f,q0,q1,(q _ (by omega)).mpr (by omega),y,by omega,by omega,o,e,d,by omega,by omega,
       by omega,o,e,by omega,fun p=>((q _ (by omega)).mp p).2 rfl,fun p=>((q _ (by omega)).mp p).1 rfl,
       ?_,mid,?_,b⟩
    · intro z h
      have g : z<a ∧ z≠i ∧ z≠j ∧ z+1≠i ∧ z+1≠j := by
        rcases h with h|h|h|h <;> omega
      apply iff_of_true ((q _ g.1).mpr (by omega))
      by_cases p : z+1=a
      · rw [p,show 3*a+a=4*a+0 by omega];exact a0
      exact (q _ (by omega)).mpr (by omega)
    intro z z';rw [top];omega
  have t (z) (g : 4*a<z) :
      P z ↔ (4*a+2≤z ∧ z<4*a+i) ∨ (4*a+k+j<z ∧ z≤5*a) := by
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
    rw [top];omega
  refine Tandem.bothEven s f q0 q1 (iff_of_true a0 (by
    rw [Nat.add_assoc];exact (q _ (by omega)).mpr (by omega))) ?_ ?_ ?_ b mid
    ⟨i,by omega,by omega,fun p=>((q _ (by omega)).mp p).1 rfl⟩
  · intro z p
    by_cases v : z≤4*a
    · exact .inl v
    have :=(t z (by omega)).mp p;omega
  · rw [Tandem.stripCount P (by omega : 4*a+2≤4*a+2) (by omega : 4*a+2≤4*a+i) (by omega)
      (by intro z l u;rw [t z (by omega)];omega)];omega
  rw [Tandem.stripCount P (by omega : 4*a+k+1≤4*a+k+j+1)
    (by omega : 4*a+k+j+1≤5*a+1) (by omega)
    (by intro z l u;rw [t z (by omega)];omega)];omega

#print axioms lagOdd
end
end Screen.Coast.Narrow
