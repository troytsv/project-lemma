import DuoPassSalty
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shore
variable {l u d m : Nat}
theorem Lower.push (s : Bounds a c k n) (h : Lower a c P)
    (l : k+2<x) (u : x≤a) (r : n<j) (v : j≤k+2)
    (e : pop P (4*a+2) (4*a+j)%2=0) : Answer a c P (3*a+x) (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have p:=h.q (3*a+x) (by omega) (by omega)
  have t:=h.q (3*a+j) (by omega) (by omega)
  let R:=duo a c P (3*a+x) (3*a+j)
  have full (z) (l:3*a≤z) (v:z≤4*a) (b:z≠3*a+x) (d:z≠3*a+j) : R z :=
    ⟨⟨h.q _ l v,by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨p,⟨t,by unfold D;omega⟩,xPlus (P:=R) s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    (full _ (by omega) (by omega) (by omega) (by omega))
    (full _ (by omega) (by omega) (by omega) (by omega)) ?_ ?_
    (two (by omega) (by omega) (by omega) (by omega) p t (by omega) h.opening c)
    (fun _ l=>full _ (by omega) (by omega) (by omega) (by omega)) ?_⟩
  · intro z t;have :=h.cap _ t.1.1;have :=t.2;unfold D at this;omega
  · rw [Gap.add R (by omega : 4*a+2≤4*a+j) (by omega),
        pop0 (l:=4*a+j) (by intro z l u p;have :=p.2;unfold D at this;omega),Nat.add_zero,
        popEq (Q:=P) (by intro z l u;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact e
  apply stock s
  apply maxTwo (i:=j) (j:=j)
  intro z l u t;by_cases e : z=j
  · exact .inl e
  exact False.elim (t (full _ (by omega) (by omega) (by omega) (by omega)))

theorem Lower.lowExit (s : Bounds a c k n) (h : Lower a c P)
    (l : n<b) (u : b≤k+2) : ¬goodAt a c off P (3*a+b) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  rintro ⟨p,w⟩
  have q:=h.q (3*a+2) (by omega) (by omega)
  apply (recursion.mp w).2
  refine ⟨_,⟨q,by unfold D;omega⟩,bare s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_
    (.inl ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
    (two (by omega) (by omega) (by omega) (by omega) p q (by omega) h.opening c) ?_⟩
  · intro z t;have :=h.cap _ t.1.1;have g:=t.1.2;have d:=t.2;unfold D at g d;omega
  apply maxTwo (i:=b) (j:=b)
  intro z l u t;by_cases e : z=b
  · exact .inl e
  exact False.elim (t ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)

theorem Lower.preExit (s : Bounds a c k n) (h : Lower a c P) (b) (l : k+2<b) (u : b≤a)
    (g : ∃ z,4*a+n<z ∧ z<4*a+k+2 ∧ P z) : ¬goodAt a c off P (3*a+b) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases e : pop P (4*a+2) (4*a+(n+1))%2=0
  · exact (h.push s (by omega) (by omega) (by omega) (by omega) e).reject
  obtain ⟨z,ll,v,p⟩:=g
  have m:=monoPop (l:=4*a+(n+1)) P (by omega : z+1≤4*a+k+2)
  rw [grow _ (by omega),bit1 p] at m
  obtain ⟨t,r,u,q,w⟩:=popMin (show pop P (4*a+(n+1)) (4*a+k+2)≠0 by omega)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤t)
  refine (h.push s (by omega) (by omega) (by omega : n<j+1) (by omega) ?_).reject
  rw [Gap.add _ (by omega : 4*a+2≤4*a+(n+1)) (by omega),← Nat.add_assoc (4*a) j 1,
      grow _ (by omega),bit1 q,pop0 (l:=4*a+(n+1)) w]
  omega

#print axioms Lower.preExit

end Shore
end
end Screen.Coast.Narrow


