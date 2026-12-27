import CrossForm
import CrossShelf
import CoastPassLedge
namespace Screen.Coast.Cross
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem Form.tip (s:Bounds a c k n) (h:Form a c k n i j b P)
    (l:4*a-1≤x) (u:x≤4*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.bnd;unfold kinds at this
  let t:=if i=n then n+2 else n
  have tg:(t=n+2 ∧ i=n) ∨ (t=n ∧ i<n ∧ i%2=1) := by unfold t;split <;> omega
  let R:=duo a c P x (3*a+t)
  have r:Room a c (3*a) P:=⟨h.f.toReady,fun z l u=>h.f.haveAt z l (by omega)⟩
  have f:Room a c (3*a) R:=CrestPass.kept s.toSize r (by omega) (by omega)
  have q (z) (w:z<k+n):R (3*a+z) ↔ z≠t:=by
    unfold R duo cut;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold D;omega
  have edge:R (4*a) ↔ ¬R (3*a+(k+n)):=by
    unfold R duo cut
    rw [and_iff_right (h.f.haveAt _ (by omega) (by omega)),
      and_iff_right (h.f.haveAt (3*a+(k+n)) (by omega) (by omega))]
    unfold D;omega
  have up (z) (v:4*a<z):R z ↔ z<4*a+t ∧ z≠4*a+i:=by
    by_cases e:z≤5*a
    · unfold R duo cut;rw [h.top z v e];unfold D;omega
    unfold R duo cut D;omega
  suffices Loss a c off R from (h.f.pairOn (by omega) (by omega) (by omega) (by omega)
    (by unfold D;omega) this).reject
  rcases tg with ⟨eq,rfl⟩ | ⟨eq,g,d⟩
  · have e:Narrow.even a R:=by
      have ep:Narrow.even a P:=by
        unfold Narrow.even;rw [pop0 (by intro z l u v;exact v (h.f.haveAt _ (by omega) (by omega)))]
      exact Narrow.two (by omega) (by omega) (by omega) (by omega) (h.f.haveAt x (by omega) (by omega))
        (h.f.haveAt (3*a+t) (by omega) (by omega)) (by omega) ep c
    refine Shelf.Panel.loss s (P:=R) ⟨⟨f,(q 0 (by omega)).mpr (by omega),?_,?_,?_,edge⟩,
      (q 1 (by omega)).mpr (by omega),e,?_,?_,?_,?_,?_⟩
    · intro w l u _;rw [q _ (by omega),q _ (by omega)];omega
    · rw [q _ (by omega),q _ (by omega),q _ (by omega)];omega
    · intro w l u;rw [q _ u,eq]
    · intro z p
      by_cases v:4*a<z
      · have :=(up z v).mp p;omega
      omega
    · intro w l u _;rw [up _ (by omega),up _ (by omega)];omega
    · rw [up _ (by omega)];omega
    · rw [up _ (by omega),up _ (by omega)];omega
    exact fun _=>(q _ (by omega)).mpr (by omega)
  exact ledge (i:=i) s f ⟨by omega,g,.inl d⟩ (fun z w=>by rw [q z w,eq]) edge
    (fun z v=>by rw [up z v,eq])

#print axioms Form.tip
end
end Screen.Coast.Cross
