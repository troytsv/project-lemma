import CoastPassReply
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace Islands
variable {l u r' : Nat}

theorem Odd.reloadX (sz : Bounds a c k n) (h : Odd a c k n P)
    (m : matched a k n P) (l : 2≤i) (u : i≤n) (e : i%2=0) (p : P (4*a+i))
    (g : ∀ r, 2≤r → r<i → ¬P (4*a+r))
    (v : ∃ z, 4*a+i<z ∧ z≤4*a+n ∧ P z) : Reply a c k n P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  obtain ⟨z,l',u',q⟩:=v
  have b:=monoPop (l:=4*a+i+1) P (by omega : z+1≤4*a+n+1)
  rw [grow _ (by omega),bit1 q] at b
  obtain ⟨t,lo,hi,r,w⟩:=popMin (show pop P (4*a+i+1) (4*a+n+1)≠0 by omega)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤t by omega)
  have qj : P (3*a+j) := down sz h.f r (by omega) (by unfold D;omega)
  obtain ⟨f,b,d,no⟩:=h.gap
  have jf : j<f := Nat.lt_of_not_ge (fun y=>no (down sz h.f r (by omega) (by unfold D;omega)))
  have keep : cut a c P (3*a+j) (4*a+i) := ⟨p,by unfold D;omega⟩
  refine ⟨3*a+j,by omega,by omega,qj,⟨h.take sz (by omega),⟨i,l,u,e,keep,fun r l u p=>g _ l u p.1⟩,
    ?_,?_⟩,h.hold sz m _ (by omega) (by omega) (fun _=>by unfold D;omega)⟩
  · rw [popSingle (by omega) (by omega) keep]
    intro x b t v
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤x by omega)
    have h' := v.2;unfold D at h'
    by_cases l : d<i
    · exact False.elim (g d (by omega) l v.1)
    by_cases u : i<d
    · exact False.elim (w _ (by omega) (by omega) v.1)
    omega
  rw [popEq (Q:=P)]
  · exact h.right
  intro y l u
  apply and_iff_left_of_imp; intro p
  obtain ⟨f,b,d,no⟩:=h.gap
  have jf : j<f := Nat.lt_of_not_ge (fun y=>no (down sz h.f r (by omega) (by unfold D;omega)))
  exact fun c' => by unfold D at c';exact no (down sz h.f p (by omega) (by unfold D;omega))

theorem Odd.reloadY (sz : Bounds a c k n) (h : Odd a c k n P)
    (m : matched a k n P) (l : 1≤t) (u : t≤n) (p : P (4*a+k+t))
    (g : ∀ z, 4*a+k+t<z → z<5*a → ¬P z)
    (v : ∃ z, 4*a+k+1≤z ∧ z<4*a+k+t ∧ P z) : Reply a c k n P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  obtain ⟨z,l',u',q⟩:=v
  obtain ⟨f,b,d,no⟩:=h.gap
  have z' : 4*a+k+f<z := Nat.lt_of_not_ge (fun y=>no (down sz h.f q (by omega) (by unfold D;omega)))
  have qj : P (3*a+(t-1)) := down sz h.f q (by omega) (by unfold D;omega)
  have keep : cut a c P (3*a+(t-1)) (4*a+k+t) := ⟨p,by unfold D;omega⟩
  have eq (y) (l : 4*a+2≤y) (u : y≤4*a+n) : cut a c P (3*a+(t-1)) y ↔ P y := by
    apply and_iff_left_of_imp;intro r v
    unfold D at v
    exact no (down sz h.f r (by omega) (by unfold D;omega))
  obtain ⟨i,b',t',e,w,m'⟩:=h.headX
  refine ⟨3*a+(t-1),by omega,by omega,qj,⟨h.take sz (by omega),
    ⟨i,b',t',e,(eq _ (by omega) (by omega)).mpr w,fun z l u p=>m' _ l u p.1⟩,
    ?_,?_⟩,h.hold sz m _ (by omega) (by omega) (fun _=>by unfold D;omega)⟩
  · rw [popEq (Q:=P) (by intro z l u;exact eq z l (by omega))];exact h.left
  rw [popSingle (by omega) (by omega) keep]
  intro x b ux v
  have h' := v.2;unfold D at h'
  by_cases y : 4*a+k+t < x
  · exact False.elim (g _ y ux v.1)
  omega

theorem Odd.play (sz : Bounds a c k n) (h : Odd a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=1) : Reply a c k n P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  by_cases m : matched a k n P
  · obtain ⟨i,l,u,e,p,g⟩:=h.headX
    by_cases v : ∃ z, 4*a+i<z ∧ z≤4*a+n ∧ P z
    · exact h.reloadX sz m l u e p g v
    obtain ⟨y,b,s,q,w⟩:=greatest (show pop P (4*a+k+1) (5*a)≠0 by have :=h.right;omega)
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a+k≤y by omega)
    by_cases r : ∃ z, 4*a+k+1≤z ∧ z<4*a+k+j ∧ P z
    · exact h.reloadY sz m (by omega) (by omega) q w r
    refine h.sole sz d m j (by omega) (by omega) q l u e p ?_ ?_
    · intro z b d q
      obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤z by omega)
      by_cases b : k<i
      · exact False.elim (g k (by omega) b q)
      exact Nat.le_antisymm (Nat.le_of_not_gt (fun t=>v ⟨_,t,d,q⟩)) (by omega)
    intro z b d q
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun t=>w z t d q)) (Nat.le_of_not_gt (fun t=>r ⟨_,b,t,q⟩))
  exact h.repair sz m

#print axioms Odd.play
end Islands
end
end Screen.Coast.Narrow
