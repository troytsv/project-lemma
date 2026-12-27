import NearLineMiddleAnchorReserveCascade
import NearLineMiddleFringeBriefLast
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Court.left (s : Size a c) (f : Court a c q P) (i : Nat) (v : i≤c-2) : P (a+i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo;exact (f.row _ (by omega)).mpr (by omega)

theorem Court.stock (s : Size a c) (f : Court a c q P) : Spine.Stock a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo;have := f.hi
  exact .inr ⟨c-1,c-1+q,by omega,by omega,by omega,fun i _ d=>f.row i d⟩

theorem Court.oddB (s : Size a c) (f : Court a c q P) : above a P%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := (f.stock s).even s
  have pre : U a P (c-3)=c-3 := by
    unfold U;rw [popfull (fun z l u=>by obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact f.left s _ (by omega))];omega
  unfold U at pre
  unfold above;rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega)];omega

theorem Court.right (s : Size a c) (f : Court a c q P) (z : Nat) (l : a+k a c≤z) (v : z<2*a) :
    P z := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  exact (f.stock s).high s (by omega) v

theorem Court.center (s : Size a c) (f : Court a c q P) : P (a+2*(c-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  exact (f.stock s).high s (by omega) (by omega)

theorem Court.rowC (s : Size a c) (f : Court a c q P) (l : 2*a≤z)
    (r : z<2*a+(c-1)) : P z :=
  (f.zone _ l (by have := s.width;have := s.offset;omega)).mpr r

theorem Court.before (s : Size a c) (f : Court a c q P) (l : a≤z)
    (r : z<a+(c-2)) : P z := by
  have := s.width;have := s.offset
  rw [show z=a+(z-a) by omega];exact f.left s _ (by omega)

theorem Court.total (s : Size a c) (f : Court a c q P) : U a P (c-2)%2=0 := by
  have := s.even;have := s.offset
  unfold U; rw [popfull (fun _ j r=>f.before s j r)];omega

theorem Court.midEven (s : Size a c) (f : Court a c q P) (l : i<c-2) (e : i%2=0) :
    goodAt a c off (cut a c P (2*a+i)) (a+2*(c-1)) := by
  have := s.width;have := s.offset;have := s.even
  have g := common s
  have lo := lowLaw s
  let Q := duo a c P (2*a+i) (a+2*(c-1))
  have p := survives (a:=a) (c:=c) (x:=2*a+i) (f.center s) (by omega) (by omega)
  have b : above a Q+1=above a P :=
    (dPop (by omega) (by omega) (by omega) p).trans (cPop (by omega) (by omega))
  have := f.oddB s
  refine ⟨p,LowC.Plate.evenWin (l:=i) (t:=c-1) s lo g.high g.hall
    (extendedE s lo g.high g.hall) (P:=Q) ?_ e⟩
  refine ⟨duoFrame f.toFrame (by omega) (by omega),l,by omega,by omega,by omega,?_,?_,by omega,?_,?_⟩
  · exact fun _ j => (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.left s _ (by omega))
  · intro z j t
    unfold k at j
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.right s _ j t)
  · intro z j t
    unfold Q;rw [duoEq,f.zone _ j t];unfold D;omega
  intro z j t
  have := f.roof _ j t.1.1; have := t.2;unfold D at this;omega

theorem Court.midEnd (s : Size a c) (f : Court a c q P) :
    goodAt a c off (cut a c P (2*a+(c-2))) (a+2*(c-1)) := by
  have := s.width;have := s.offset;have := s.even
  have g := common s
  have lo := lowLaw s
  let Q := duo a c P (2*a+(c-2)) (a+2*(c-1))
  have p := survives (a:=a) (c:=c) (x:=2*a+(c-2)) (f.center s) (by omega) (by omega)
  have b : above a Q+1=above a P :=
    (dPop (by omega) (by omega) (by omega) p).trans (cPop (by omega) (by omega))
  have := f.oddB s
  have bound : ∀ z, Q z → z<2*a+(c-2) := by
    intro z h
    by_cases j : z<2*a
    · omega
    by_cases k : z<3*a
    · have := (f.zone _ (by omega) k).mp h.1.1;have := h.1.2;unfold D at this;omega
    have := f.roof _ (by omega) h.1.1;have := h.2;unfold D at this;omega
  have full : ∀ z, 2*a≤z → z<2*a+(c-2) → Q z := fun _ j t=>
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.rowC s j (by omega))
  refine ⟨p,(protectedLaw s lo g.high g.hall).even (r:=c-2) (P:=Q)
    (duoFrame f.toFrame (by omega) (by omega)) bound (by omega) (by omega) (by omega)
    (fun _ _=>full _ (by omega) (by omega)) (fun q=>by have := bound _ q;omega)
    ?_ (by omega) ?_ ⟨id,by intro i j h;omega⟩⟩
  · unfold T
    rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),popfull full,
      pop0 (l:=2*a+(c-2)) (by intro z j t p;have := bound _ p;omega)]
    omega
  exact fun _=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    (f.right s _ (by unfold k;omega) (by omega))

end
end NearPass.Anchor.Reserve
