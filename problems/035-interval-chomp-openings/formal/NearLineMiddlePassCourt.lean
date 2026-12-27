import NearLineMiddlePassLiveWin
namespace NearPass.Wing
open Interval NearRim Band Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Court (a c : Nat) (P : Board) extends Frame a c P where
  left : ∀ i, i≤c-2 → P (a+i)
  right : ∀ i, a+k a c≤i → i<2*a → P i
  center : P (a+2*(c-1))
  odd : above a P%2=1
  zone : ∀ z, 2*a≤z → z<3*a → (P z ↔ z<2*a+(c-1))
  roof : ∀ z, 3*a≤z → P z → z<3*a+(c-2)
  tip : P (3*a+(c-3))
  live : pop P (3*a) (3*a+(c-2))%2=1

theorem Court.row (s : Size a c) (f : Court a c P) (l : 2*a≤z)
    (r : z<2*a+(c-1)) : P z :=
  (f.zone _ l (by have := s.width;have := s.offset;omega)).mpr r

theorem Court.before (s : Size a c) (f : Court a c P) (l : a≤z)
    (r : z<a+(c-2)) : P z := by
  have := s.width;have := s.offset
  rw [show z=a+(z-a) by omega];exact f.left _ (by omega)

theorem Court.total (s : Size a c) (f : Court a c P) : U a P (c-2)%2=0 := by
  have := s.even;have := s.offset
  unfold U; rw [popfull (fun _ j r=>f.before s j r)];omega

theorem Court.midEven (s : Size a c) (f : Court a c P) (l : i<c-2) (e : i%2=0) :
    goodAt a c off (cut a c P (2*a+i)) (a+2*(c-1)) := by
  have := s.width;have := s.offset;have := s.even
  have g := common s
  have lo := lowLaw s
  let Q := duo a c P (2*a+i) (a+2*(c-1))
  have p := survives (a:=a) (c:=c) (x:=2*a+i) f.center (by omega) (by omega)
  have b : above a Q+1=above a P :=
    (dPop (by omega) (by omega) (by omega) p).trans (cPop (by omega) (by omega))
  have := f.odd
  refine ⟨p,LowC.Plate.evenWin (l:=i) (t:=c-1) s lo g.high g.hall
    (extendedE s lo g.high g.hall) (P:=Q) ?_ e⟩
  refine ⟨duoFrame f.toFrame (by omega) (by omega),l,by omega,by omega,by omega,?_,?_,by omega,?_,?_⟩
  · exact fun _ j => (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.left _ (by omega))
  · intro z j t
    unfold k at j
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.right _ j t)
  · intro z j t
    unfold Q;rw [duoEq,f.zone _ j t];unfold D;omega
  intro z j t
  have := f.roof _ j t.1.1; have := t.2;unfold D at this;omega

theorem Court.midEnd (s : Size a c) (f : Court a c P) :
    goodAt a c off (cut a c P (2*a+(c-2))) (a+2*(c-1)) := by
  have := s.width;have := s.offset;have := s.even
  have g := common s
  have lo := lowLaw s
  let Q := duo a c P (2*a+(c-2)) (a+2*(c-1))
  have p := survives (a:=a) (c:=c) (x:=2*a+(c-2)) f.center (by omega) (by omega)
  have b : above a Q+1=above a P :=
    (dPop (by omega) (by omega) (by omega) p).trans (cPop (by omega) (by omega))
  have := f.odd
  have bound : ∀ z, Q z → z<2*a+(c-2) := by
    intro z h
    by_cases j : z<2*a
    · omega
    by_cases k : z<3*a
    · have := (f.zone _ (by omega) k).mp h.1.1;have := h.1.2;unfold D at this;omega
    have := f.roof _ (by omega) h.1.1;have := h.2;unfold D at this;omega
  have full : ∀ z, 2*a≤z → z<2*a+(c-2) → Q z := fun _ j t=>
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.row s j (by omega))
  refine ⟨p,(protectedLaw s lo g.high g.hall).even (r:=c-2) (P:=Q)
    (duoFrame f.toFrame (by omega) (by omega)) bound (by omega) (by omega) (by omega)
    (fun _ _=>full _ (by omega) (by omega)) (fun q=>by have := bound _ q;omega)
    ?_ (by omega) ?_ ⟨id,by intro i j h;omega⟩⟩
  · unfold T
    rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),popfull full,
      pop0 (l:=2*a+(c-2)) (by intro z j t p;have := bound _ p;omega)]
    omega
  exact fun _=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    (f.right _ (by unfold k;omega) (by omega))

end
end NearPass.Wing
