import DuoPassChannel
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shore
variable {l u d m : Nat}

theorem Calm.inlet (h : Calm a c k n r P) (s : Bounds a c k n)
    (guard : Shell.Guard a c k n) (l : 3≤x) (u : x≤n+1) :
    ¬goodAt a c off P (3*a+(k+x)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.xu;have :=h.xl
  by_cases b : pop P (4*a+k+3) (4*a+k+x)%2=0
  · exact h.turn s (by omega : 2≤2) h.xl (by omega) u b
  by_cases y : P (4*a+k+2)
  · exact h.mouth s guard (by omega : 2<x) u (by omega) (.inl rfl) y (by intros;omega) (by omega)
  obtain ⟨z,t,v,p,low⟩:=popMin (show pop P (4*a+k+3) (4*a+k+x)≠0 by omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤z)
  by_cases q : i≤r
  · apply h.turn s (by omega) q (by omega) u
    rw [Gap.add _ (by omega : 4*a+k+3≤4*a+k+i+1) (by omega),
      grow _ (by omega),bit1 p,pop0 low] at b
    omega
  refine h.mouth s guard (by omega : i<x) u (by omega) (.inr (by omega)) p ?_ (by omega)
  intro z l u g
  by_cases e : z=4*a+k+2
  · exact y (e ▸ g)
  exact low _ (by omega) u g

theorem Lower.withGuard (s : Bounds a c k n) (h : Lower a c P)
    (guard : Shell.Guard a c k n) (x) (l : 3*a+n<x) (u : x≤4*a)
    (g : ∀ z,2≤z → z≤n → P (4*a+z) → (∀ r,2≤r → r<z → ¬P (4*a+r)) → z%2=0) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases low : b≤k+2
  · exact h.lowExit s (by omega) low
  by_cases e : pop P (4*a+2) (4*a+(n+1))%2=0
  · exact (h.push s (by omega) (by omega) (by omega) (by omega) e).reject
  by_cases m : ∃ z,4*a+n<z ∧ z<4*a+k+2 ∧ P z
  · exact h.preExit s b (by omega) (by omega) m
  obtain ⟨z,t,v,p,lt⟩:=popMin (show pop P (4*a+2) (4*a+(n+1))≠0 by omega)
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
  have q : ∀ i,2≤i → i<r → ¬P (4*a+i):=fun i l u=>lt _ (by omega) (by omega)
  have d:=g r (by omega) (by omega) p q
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤b)
  exact Calm.inlet (r:=r) ⟨h,fun _ l u p=>m ⟨_,l,u,p⟩,by omega,by omega,d,p,q,
    by rw [Nat.add_assoc];omega⟩ s guard (by omega) (by omega)

#print axioms Lower.withGuard

end Shore
end
end Screen.Coast.Narrow
