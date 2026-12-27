import CoastPassStrandLoss
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

theorem lastX (s:Bounds a c k n) (f:Room a c (4*a+1) P)
    (full:∀ t, 1≤t → t≤n → P (4*a+t)) (cap:∀ z, P z → z<5*a+n)
    (x) (l:4*a-1≤x) (u:x≤4*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P x (3*a+(n+1))
  have g : Room a c (3*a) P:=⟨f.toReady,fun z l u=>f.haveAt _ l (by omega)⟩
  have q (j) (h:j≤a) : R (3*a+j) ↔ j≠n+1 ∧ 3*a+j≠x := by
    unfold R duo cut D
    rw [and_iff_right (f.haveAt (3*a+j) (by omega) (by omega))];omega
  have t (j) (l:1≤j) (u:j≤n) : R (4*a+j) :=
    ⟨⟨full j l u,by unfold D;omega⟩,by unfold D;omega⟩
  have w:=f.haveAt (3*a+(n+1)) (by omega) (by omega)
  rintro ⟨p,b⟩
  apply (recursion.mp b).2
  refine ⟨_,⟨w,by unfold D;omega⟩,Strand.Rack.loss (P:=R) s
    ⟨⟨CrestPass.kept s.toSize g (by omega) (by omega),(q 0 (by omega)).mpr (by omega),?_,?_,?_⟩,
    (q _ (by omega)).mpr (by omega),Narrow.two (by omega) u (by omega) (by omega) p w (by omega) ?_ c,?_,?_⟩⟩
  · intro j l u;rw [q _ (by omega)];omega
  · rw [show 4*a=3*a+a by omega,q _ (by omega),q _ (by omega)];omega
  · intro i l u o;rw [q _ (by omega),q _ (by omega)];omega
  · unfold Narrow.even
    rw [pop0 (by intro j l u p;exact p (f.haveAt _ (by omega) (by omega)))]
  · intro z p;have :=cap _ p.1.1;have :=p.1.2;have w:=p.2;unfold D at this w;omega
  intro i l u o; exact iff_of_true (t _ l (by omega)) (t _ (by omega) (by omega))

#print axioms lastX
end
end Screen.Coast
