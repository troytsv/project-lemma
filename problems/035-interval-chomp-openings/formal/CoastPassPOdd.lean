import CoastPassExitA
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

theorem pOdd (s : Bounds a c k n) (f : Room a c (4*a+1) P)
    (top : ∀ x,P x → x<6*a) (full : ∀ z, 4*a<z → z<4*a+j → P z)
    (l : 1≤j) (u : j≤n) (o : j%2=1) : ¬Loss a c off (cut a c P (3*a+j)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (3*a+j) (3*a+(n+j))
  have q(z) (l:3*a≤z) (u:z≤4*a) := f.haveAt z (by omega) (by omega)
  have g : Room a c (3*a) P := ⟨f.toReady,fun z l u=>f.haveAt z l (by omega)⟩
  have f' : Room a c (3*a) R := CrestPass.kept s.toSize g (by omega) (by omega)
  have d : Narrow.even a P := by
    unfold Narrow.even;rw [pop0 (by intro z l u p;exact p (q _ (by omega) (by omega)))]
  have debt : Narrow.even a R := Narrow.two (by omega) (by omega) (by omega) (by omega)
    (q _ (by omega) (by omega)) (q _ (by omega) (by omega)) (by omega) d c
  have keep (z) (l:3*a≤z) (u:z≤4*a) (b:z≠3*a+j) (v:z≠3*a+(n+j)) : R z :=
    ⟨⟨q _ l u,by unfold D;omega⟩,by unfold D;omega⟩
  have sync : R (4*a) ↔ R (3*a+k+n) := by
    apply iff_of_true <;> exact keep _ (by omega) (by omega) (by omega) (by omega)
  have few : pop (CrestPass.hole a R) (n+1) (k+1)≤2 := by
    apply maxTwo (i:=n+j) (j:=n+j)
    intro z l u t;by_cases e : z=n+j
    · exact .inl e
    exact False.elim (t (keep _ (by omega) (by omega) (by omega) (by omega)))
  have cap (z) (w:R z) : z<4*a+j := by
    have :=top z w.1.1;have b:=w.1.2;have v:=w.2;unfold D at b v;omega
  intro no
  apply (recursion.mp no).2
  refine ⟨3*a+(n+j),⟨q _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  by_cases t:j=1
  · exact Narrow.bare s f' (keep _ (by omega) (by omega) (by omega) (by omega))
      (fun z p=>by have :=cap z p;omega) (.inr sync) debt few
  refine Narrow.xMatch (P:=R) s f' (keep _ (by omega) (by omega) (by omega) (by omega))
    (keep _ (by omega) (by omega) (by omega) (by omega)) sync
    (fun z p=>by have :=cap z p;omega) ?_ debt few
  rw [Narrow.Tandem.stripCount R (by omega : 4*a+1≤4*a+1) (by omega : 4*a+1≤4*a+j) (by omega)]
  · omega
  intro z l u;exact ⟨fun p=>by have :=cap z p;omega,fun t=>
    ⟨⟨full _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩

#print axioms pOdd
end
end Screen.Coast
