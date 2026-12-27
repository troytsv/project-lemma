import ArchGateLate
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
/-- Every surviving move except Q1, an H, or the last A beside a right omission. -/
theorem Face.cover (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Face a c k n d L p g r P) (cap : d≤k → ∀ y, P y → y<4*a+k)
    (l : x≤4*a+k) (q : x≠3*a+1) (u : x≤3*a+k ∨ 4*a≤x)
    (v : d=k → x≠4*a+(k-1)) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=h.width
  by_cases b:x<3*a
  · exact h.low s o w b
  by_cases t:x=3*a
  · rw [t];exact (h.bottom s o w).reject
  intro z
  by_cases m:4*a≤x
  · have d:=(h.layer x m l).mp z.1
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le m
    obtain ⟨_,_,_,y⟩:=h.tap s o w (i:=i) (by omega) (by omega) (by intro h;have :=v h;omega)
    exact y.reject z
  by_cases e:d=k+1 ∧ x<3*a+n
  · obtain ⟨rfl,_⟩:=e
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    have r:L=k:=by omega
    exact (Rail.head s o w (r ▸ h.toRail) (j:=j) (by omega) (by omega)).reject z
  apply (h.late s o z.1 (by omega) (by omega) ?_).reject z
  intro y g l t
  by_cases i:d≤k
  · have :=cap i _ t;omega
  unfold D;omega

theorem turn (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Room a c (3*a+n) P) (u : ¬P (4*a)) (t : P (4*a+1))
    (e : ¬P (4*a-1)) (l : 3≤j) (r : j≤n-2)
    (m : ∀ i, 3≤i → i<n → (P (3*a+k+i) ↔ i≠j)) : goodAt a c off P (2*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.big
  have v:=popDrop (P:=fun _=>True) (Q:=P) (by omega : 3*a+k+(2+1)≤3*a+k+j)
    (by omega : 3*a+k+j<4*a-1) trivial (by
      intro y d g
      obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a+k≤y)
      rw [true_and,m _ (by omega) (by omega)];omega)
  rw [popfull (fun _ _ _=>trivial)] at v
  have y:=popSingle (by omega : 4*a≤4*a+1) (by omega : 4*a+1<4*a+2) t (by
    intro i d g p;have z:i≠4*a:=fun r=>u (r ▸ p);omega)
  apply (Lens.small s o w h (by omega) (by omega : 2≤2) (by omega) rfl).mpr
  refine ⟨?_,?_⟩
  · rw [Rim.popAdd P (by omega : 3*a+k+(2+1)≤4*a-1) (by omega : 4*a-1≤4*a),
      pop0 (l:=4*a-1) (r:=4*a) (by intro i g l p;apply e;rw [show 4*a-1=i by omega];exact p)]
    omega
  rintro ⟨_,_,z⟩
  have p:P (4*a-2):=by
    rw [show 4*a-2=3*a+k+(n-1) by omega]
    exact (m _ (by omega) (by omega)).mpr (by omega)
  have d:=z _ (by omega) (by omega) p (by intro i g l q;apply e;rw [show 4*a-1=i by omega];exact q)
  simp at d;omega
#print axioms Face.cover
#print axioms turn
end Gate
end
end Current.Wide.Arch

