import CoastPassLongExit
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


namespace Shore
variable {l m u : Nat}

theorem Lower.spur (s : Bounds a c k n) (h : Lower a c P) (u : j<n)
    (head : ∃ i,2≤i ∧ i<j ∧ i%2=0 ∧ P (4*a+i) ∧ ∀ z, P z → 4*a<z → 4*a+i≤z)
    (odd : pop P (4*a+2) (4*a+j)%2=1) (b : P (5*a)) :
    Answer a c P (3*a+j) (3*a+n) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  obtain ⟨i,l,u',e,q,g⟩:=head
  have p :=h.q (3*a+j) (by omega) (by omega)
  have t :=h.q (3*a+n) (by omega) (by omega)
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
    exact odd
  have ξ:=popDrop (Q:=cut a c P (3*a+j)) (by omega : 3*a+i+1≤3*a+j)
    (by omega : 3*a+j<3*a+n+1) p (by intro z l u;exact and_congr_right fun _=>by unfold D;omega)
  have ζ:=popDrop (Q:=R) (by omega : 3*a+i+1≤3*a+n)
    (by omega : 3*a+n<3*a+n+1) (show cut a c P (3*a+j) (3*a+n) from ⟨t,by unfold D;omega⟩)
    (by intro z l u;exact and_congr_right fun _=>by unfold D;omega)
  rw [popfull (P:=P) (by intro z l u;exact h.q _ (by omega) (by omega))] at ξ
  omega

theorem Lower.evenTail (s : Bounds a c k n) (h : Lower a c P) (l : 3≤j) (u : j≤n) (v : ¬P (5*a))
    (o : pop P (4*a+k+j+1) (5*a)%2=0) :
    ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e

  rintro ⟨p,g⟩
  have z:=h.q (3*a+2) (by omega) (by omega)
  apply (recursion.mp g).2
  refine ⟨_,⟨z,by unfold D;omega⟩,?_⟩
  let R:=duo a c P (3*a+j) (3*a+2)
  have q (z) (l:3*a≤z) (v:z≤4*a) (d:z≠3*a+j) (r:z≠3*a+2) : R z :=
    ⟨⟨h.q z l v,by unfold D;omega⟩,by unfold D;omega⟩
  have cap (z) (w : R z) (l : 4*a<z) : 4*a+k+j<z ∧ z<5*a := by
    have :=h.cap _ w.1.1;have b:=w.1.2;have t:=w.2;unfold D at b t
    have ne : z≠5*a :=by rintro rfl;exact v w.1.1
    omega
  refine Screen.DuoPass.FifthHigh.pureY s (P:=R) (CrestPass.kept s.toSize h.f (by omega) (by omega))
    (q _ (by omega) (by omega) (by omega) (by omega))
    (q _ (by omega) (by omega) (by omega) (by omega))
    (fun z l u=>q _ (by omega) (by omega) (by omega) (by omega))
    (two (by omega) (by omega) (by omega) (by omega) p z (by omega) h.opening c)
    (fun z p b=>by have :=cap z p b;omega) ?_ ⟨j,by omega,by omega,fun v=>v.1.2 (.inl rfl)⟩
  rw [Gap.add R (by omega : 4*a+k+1≤4*a+k+j+1) (by omega),
      pop0 (by intro z l u p;have :=p.1.2;unfold D at this;omega),Nat.zero_add,
      popEq (Q:=P) (by intro z l u;exact ⟨fun w=>w.1.1,fun w=>⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
  omega



theorem Lower.interior (s : Bounds a c k n) (h : Lower a c P)
    (l:2≤i) (w:i+1<j) (e:i%2=0) (u:j≤n)
    (p : P (4*a+i)) (g : ∀ z, P z → 4*a<z → 4*a+i≤z)
    (v : ¬P (5*a)) (o : pop P (4*a+k+j+1) (5*a)%2=1) :
    ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  rintro ⟨t,r⟩
  have y:=h.q (3*a+(i+1)) (by omega) (by omega)
  let R:=duo a c P (3*a+j) (3*a+(i+1))
  have q (z) (l:3*a≤z) (u:z≤4*a) (d:z≠3*a+j) (b:z≠3*a+(i+1)) : R z :=
    ⟨⟨h.q _ l u,by unfold D;omega⟩,by unfold D;omega⟩
  have m : R (4*a+i) := ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
  apply (recursion.mp r).2
  refine ⟨_,⟨y,by unfold D;omega⟩,bothOddBound (P:=R) s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    (q _ (by omega) (by omega) (by omega) (by omega))
    (q _ (by omega) (by omega) (by omega) (by omega)) ?_
    ⟨j,by omega,by omega,fun p=>p.1.2 (.inl rfl)⟩
    ⟨i,l,by omega,e,m,fun z l u r=>by have :=g _ r.1.1 (by omega);omega⟩ ?_ ?_
    (two (by omega) (by omega) (by omega) (by omega) t y (by omega) h.opening c)
    (.inl (iff_of_true (q _ (by omega) (by omega) (by omega) (by omega))
      (q _ (by omega) (by omega) (by omega) (by omega))))⟩
  · intro z t;have :=h.cap _ t.1.1;have d:=t.2;have b:=t.1.2;unfold D at d b
    have ne:z≠5*a:=by rintro rfl;exact v t.1.1
    unfold segment;omega
  · rw [popSingle (by omega) (by omega) m]
    intro z l u p;have :=p.2;unfold D at this;have :=g _ p.1.1 (by omega);omega
  rw [Gap.add R (by omega : 4*a+k+1≤4*a+k+j+1) (by omega),
      pop0 (by intro z l u p;have :=p.1.2;unfold D at this;omega),Nat.zero_add,
      popEq (Q:=P) (by intro z l u;exact ⟨fun r=>r.1.1,fun r=>⟨⟨r,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
  exact o

#print axioms Lower.interior
#print axioms Lower.spur
#print axioms Lower.evenTail

end Shore
end
end Screen.Coast.Narrow
