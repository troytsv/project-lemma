import ZeroPassLowRim
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem Broken.odd (s : Bounds a c k m) (h : Broken a c k m j P)
    (last : P (3*a+(k+(m-1)))) (e : shortfall a P m%2=1) :
    Loss a c off (duo a c P (3*a-1) (2*a+(m-2))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.head.pos
  let R:=duo a c P (3*a-1) (2*a+(m-2))
  have t (z) (v : z<m-2) : R (3*a+z) ↔ P (3*a+z) := by
    unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  apply wipe (P:=R) s ((h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega))
  · exact fun q=>h.head.holes _ (by omega) (by omega) q.1.1
  · exact ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩
  · intro z p; have :=h.cap z p.1.1;have :=p.2;unfold D at this;omega
  · intro z u;unfold R;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))]
    unfold Gone D;omega
  · intro z l u
    unfold R;rw [duo_eq];unfold Gone D
    constructor
    · intro p;have :=p.2;omega
    rintro rfl;exact ⟨last,by omega⟩
  unfold shortfall at e ⊢
  rw [Rim.popAdd _ (j:=m-3+1) (by omega) (by omega),
    pop0 (l:=m-3+1) (fun z l u p=>p (h.lo _ (by omega) (by omega))),Nat.add_zero] at e
  rwa [popEq (P:=CrestPass.hole a R) (Q:=CrestPass.hole a P)
    (fun z _ u=>not_congr (t _ (by omega)))]

theorem Broken.forbid (s : Bounds a c k m) (h : Broken a c k m j P) :
    ¬goodAt a c off P (3*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.early
  rintro ⟨_,t⟩
  have noV : ¬ Loss a c off (duo a c P (3*a-1) (3*a+(m+1))) :=
    fun d=>(Interval.recursion.mp t).2 ⟨_,⟨h.mid (m+1) (by omega) (by omega),by unfold D;omega⟩,d⟩
  by_cases last : P (3*a+(k+(m-1)))
  · by_cases pe : shortfall a P m%2=1
    · exact (Interval.recursion.mp t).2 ⟨2*a+(m-2),
        ⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,h.odd s last pe⟩
    obtain ⟨i,l,u,g⟩:=h.gap
    have e : i≠m-1 := fun w=>g (by rwa [w])
    have z:=shelf s h.f h.q0 h.mid h.cap h.even h.high h.dark last
      ⟨i,l,by omega,g⟩ ⟨j,h.head.pos,by omega,h.head.even,h.head.live,h.head.holes⟩
      (by unfold shortfall at pe;omega) noV
    exact (Interval.recursion.mp t).2 ⟨4*a-2,⟨by rwa [show 4*a-2=3*a+(k+(m-1)) by omega],
      by unfold D;omega⟩,z⟩
  exact noV (h.edge s last)

#print axioms Broken.forbid

end
end Screen.DuoPass.FifthHigh.ZeroRead
