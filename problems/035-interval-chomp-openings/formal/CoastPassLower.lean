import CoastPassPortEven
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


namespace Shore
variable {l m u : Nat}


theorem Lower.low (s : Bounds a c k n) (h : Lower a c P) (x) (l : x≤3*a+1) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases v : x≤3*a
  · exact allLow s h.f (h.q _ (by omega) (by omega)) (h.q _ (by omega) (by omega))
      (h.q _ (by omega) (by omega)) x v
  rintro ⟨p,w⟩
  have q:=h.q (3*a+(n+1)) (by omega) (by omega)
  apply (recursion.mp w).2
  refine ⟨_,⟨q,by unfold D;omega⟩,?_⟩
  refine bare s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ (.inr ?_)
    (two (by omega) (by omega) (by omega) (by omega) p q (by omega) h.opening c) ?_
  · intro z t;have :=h.cap _ t.1.1;have g:=t.1.2;have d:=t.2;unfold D at g d;omega
  · apply iff_of_true <;> exact ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  apply maxTwo (i:=n+1) (j:=n+1)
  intro z l u t;by_cases e : z=n+1
  · exact .inl e
  exact False.elim (t ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)

theorem Lower.pass (s : Bounds a c k n) (h : Lower a c P)
    (l : 2≤j) (u : j≤n) (v : n<b) (w : b≤a) (p : b=n+1 ∨ j=n)
    (e : pop P (4*a+2) (4*a+j)%2=0) : Answer a c P (3*a+j) (3*a+b) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have r:=h.q (3*a+j) (by omega) (by omega)
  have t:=h.q (3*a+b) (by omega) (by omega)
  let R:=duo a c P (3*a+j) (3*a+b)
  refine ⟨r,⟨t,by unfold D;omega⟩,?_⟩
  refine xEven (P:=R) s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    (two (by omega) (by omega) (by omega) (by omega) r t (by omega) h.opening c) ?_
  · intro z t;have :=h.cap _ t.1.1;have g:=t.1.2;have d:=t.2;unfold D at g d;omega
  · rw [Gap.add R (by omega : 4*a+2≤4*a+j) (by omega),
        pop0 (l:=4*a+j) (by intro z l u p;have :=p.1.2;unfold D at this;omega),Nat.add_zero,
        popEq (Q:=P) (by intro z l u;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact e
  apply maxTwo (i:=b) (j:=b)
  intro z l u t;by_cases e : z=b
  · exact .inl e
  exact False.elim (t ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)

#print axioms Lower.low
#print axioms Lower.pass

end Shore
end
end Screen.Coast.Narrow
