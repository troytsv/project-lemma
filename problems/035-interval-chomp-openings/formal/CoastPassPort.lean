import CoastPassSpurLoss
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


namespace Shore
variable {l m u : Nat}


structure Lower (a c : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q : ∀ z, 3*a≤z → z≤4*a → P z
  cap : ∀ z, P z → z≤4*a ∨ 4*a+2≤z ∧ z≤5*a

theorem Lower.opening (h : Lower a c P) : even a P := by
  unfold even
  rw [pop0 (by intro z l u t;exact t (h.q _ (by omega) (by omega)))]

structure Port (a c n j : Nat) (P : Board) : Prop extends Lower a c P where
  l : 3≤j
  u : j<n
  o : j%2=1
  head : ∃ i,2≤i ∧ i<j ∧ i%2=0 ∧ P (4*a+i) ∧ ∀ z, P z → 4*a<z → 4*a+i≤z
  odd : pop P (4*a+2) (4*a+j)%2=1

theorem Port.tip (s : Bounds a c k n) (h : Port a c n j P) (b : P (5*a)) :
    Answer a c P (3*a+j) (3*a+n) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.o
  have p :=h.q (3*a+j) (by omega) (by omega)
  have t :=h.q (3*a+n) (by omega) (by omega)
  obtain ⟨i,l,u,e,q,g⟩:=h.head
  let R:=duo a c P (3*a+j) (3*a+n)
  refine ⟨p,⟨t,by unfold D;omega⟩,Spur.loss (i:=i) (P:=R) s ?_⟩
  have keep (z) (l:3*a≤z) (v:z≤4*a) (d:z≠3*a+j) (r:z≠3*a+n) : R z :=
    ⟨⟨h.q z l v,by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨CrestPass.kept s.toSize h.f (by omega) (by omega),
    fun _ b=>keep _ (by omega) (by omega) (by omega) (by omega),
    fun _ l u=>keep _ (by omega) (by omega) (by omega) (by omega),l,by omega,e,?_,
    ⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨b,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_,
    two (by omega) (by omega) (by omega) (by omega) p t (by omega) h.opening c⟩
  · intro z v;by_cases w : z≤4*a
    · exact .inl w
    have :=h.cap _ v.1.1;have :=g _ v.1.1 (by omega)
    have d:=v.1.2;have m:=v.2;unfold D at d m;omega
  · rw [Gap.add R (by omega : 4*a+2≤4*a+j) (by omega),
        pop0 (l:=4*a+j) (by intro z l u p;have :=p.1.2;unfold D at this;omega),Nat.add_zero,
        popEq (Q:=P) (by intro z l u;unfold R duo cut D;exact iff_of_eq (by
          apply propext;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by omega⟩,by omega⟩⟩))]
    exact h.odd
  have ξ:=popDrop (Q:=cut a c P (3*a+j)) (by omega : 3*a+i+1≤3*a+j)
    (by omega : 3*a+j<3*a+n+1) p (by intro z l u;exact and_congr_right fun _=>by unfold D;omega)
  have ζ:=popDrop (Q:=R) (by omega : 3*a+i+1≤3*a+n)
    (by omega : 3*a+n<3*a+n+1) (show cut a c P (3*a+j) (3*a+n) from ⟨t,by unfold D;omega⟩)
    (by intro z l u;exact and_congr_right fun _=>by unfold D;omega)
  rw [popfull (P:=P) (by intro z l u;exact h.q _ (by omega) (by omega))] at ξ
  omega

#print axioms Port.tip

end Shore
end
end Screen.Coast.Narrow
