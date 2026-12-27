import CoastPassPort
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


namespace Shore
variable {l m u : Nat}


theorem Port.noTip (s : Bounds a c k n) (h : Port a c n j P) (b : ¬P (5*a))
    (o : pop P (4*a+k+j+1) (5*a)%2=1) :
    ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.o
  rintro ⟨p,g⟩
  classical
  let y := if P (4*a+k+(j+1)) then 3*a+k+(j+2) else 3*a+(j+1)
  have byy : y=3*a+k+(j+2) ∧ P (4*a+k+(j+1)) ∨ y=3*a+(j+1) ∧ ¬P (4*a+k+(j+1)) := by
    unfold y; split <;> first | exact .inl ⟨rfl,by assumption⟩ | exact .inr ⟨rfl,by assumption⟩
  have ne : y≠3*a+k+n := by omega
  have w:=h.q y (by omega) (by omega)
  let R:=duo a c P (3*a+j) y
  apply (recursion.mp g).2
  refine ⟨y,⟨w,by unfold D;omega⟩,?_⟩
  have q (z) (l:3*a≤z) (v:z≤4*a) (d:z≠3*a+j) (r:z≠y) : R z :=
    ⟨⟨h.q z l v,by unfold D;omega⟩,by unfold D;omega⟩
  refine bothOddBound (P:=R) s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    (q _ (by omega) (by omega) (by omega) (by omega))
    (q _ (by omega) (by omega) (by omega) (by omega)) ?_
    ⟨j,by omega,by omega,fun v=>v.1.2 (.inl rfl)⟩ ?_ ?_ ?_
    (two (by omega) (by omega) (by omega) (by omega) p w (by omega) h.opening c) ?_
  · intro z t;have :=h.cap _ t.1.1
    have v : z≠5*a:=by rintro rfl;exact b t.1.1
    have :=t.1.2;unfold D at this;unfold segment;omega
  · obtain ⟨i,l,u,e,r,d⟩:=h.head
    exact ⟨i,l,by omega,e,⟨⟨r,by unfold D;omega⟩,by unfold D;omega⟩,
      fun z l u r=>by have :=d _ r.1.1 (by omega);omega⟩
  · rw [Gap.add R (by omega : 4*a+2≤4*a+j) (by omega),
        pop0 (l:=4*a+j) (by intro z l u p;have :=p.1.2;unfold D at this;omega),Nat.add_zero,
        popEq (Q:=P) (by intro z l u;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact h.odd
  · rcases byy with ⟨l,v⟩|⟨l,v⟩
    · have w : R (4*a+k+(j+1)) := ⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩
      rw [popSingle (by omega) (by omega) w]
      intro z b t p;have :=p.1.2;have r:=p.2;unfold D at this r;omega
    rw [Gap.add R (by omega : 4*a+k+1≤4*a+k+j+1) (by omega),
        pop0 (by intro z l u p;have :=p.1.2;unfold D at this;omega),Nat.zero_add,
        popEq (Q:=P)]
    · exact o
    intro z b t
    exact ⟨fun w=>w.1.1,fun w=>by
      have ne : z≠4*a+k+(j+1):=by rintro rfl;exact v w
      exact ⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩
  by_cases e : y=4*a
  · exact .inr (fun t l u=>q _ (by omega) (by omega) (by omega) (by omega))
  exact .inl (iff_of_true (q _ (by omega) (by omega) (by omega) (by omega))
    (q _ (by omega) (by omega) (by omega) (by omega)))

#print axioms Port.noTip

end Shore
end
end Screen.Coast.Narrow
