import CoastPassPortPass
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


namespace Shore
variable {l m u : Nat}


theorem Port.use (s : Bounds a c k n) (h : Port a c n j P) :
    ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.o
  by_cases v : P (5*a)
  · exact (h.tip s v).reject
  by_cases o : pop P (4*a+k+j+1) (5*a)%2=1
  · exact h.noTip s v o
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

#print axioms Port.use

end Shore
end
end Screen.Coast.Narrow
