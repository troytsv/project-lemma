import DuoPassYOdd
import CoastPassDouble
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

open Layers
theorem innerTwo (s : Params a c r m) (h : 10≤m) (w : 3*m≤r)
    (n : EvenY a c (a-c) m) (e : joints m u v) :
    Loss a c off (clip (5*a) (duo a c (upon a c (strand a m u v)) (3*a+2) (5*a+1))) := by
  have := s.cm;have :=s.length;have :=s.em
  have sz := bounds s h w
  let R := clip (5*a) (duo a c (upon a c (strand a m u v)) (3*a+2) (5*a+1))
  have f : Room a c (3*a) R := by
    have t := strandBound s h e (x:=3*a+2) (by unfold bandMove;omega)
    have q : innerMove a m u v (3*a+2)=5*a+1 := by unfold innerMove; repeat' split <;> try omega
    rw [q] at t
    have l := frontRoom sz.region (by omega) (strandClosed s h e).valid
    have b : Room a c (3*a) (upon a c (strand a m u v)) :=
      ⟨l.toReady,fun y b z=>l.haveAt y b (by omega)⟩
    unfold R;rw [dropClip t.2];exact kept sz.toSize b (by omega) (by omega)
  unfold joints at e
  have t (z) (l : 2*a≤z) : R z ↔
      (z≤4*a+1 ∧ z≠3*a+2) ∨ (4*a+(a-c)+3≤z ∧ z<5*a ∧ z≠4*a+(a-c)+v) := by
    have b : Physical.Board a c z := by
      rw [show z=2*a+(z-2*a) by omega];exact fullAfter sz.region (by omega) _
    unfold R clip duo cut D upon strand;rw [and_iff_left b];omega
  have p : Pairs a (a-c) m R := by
    refine ⟨?_,?_,?_⟩
    · intro j l u _;rw [t _ (by omega),t _ (by omega)];omega
    · intro j l u _;rw [t _ (by omega),t _ (by omega)];omega
    intro j l u;rw [t _ (by omega)];omega
  refine runOdd sz n (P:=R) ⟨f,(t _ (by omega)).mpr (by omega),(t _ (by omega)).mpr (by omega),
    mt (t _ (by omega)).mp (by omega),?_,(t _ (by omega)).mpr (by omega),
    .inl p,p.parity sz,?_⟩
  · intro z l;by_cases d : 2*a≤z
    · have := (t _ d).mp l;omega
    omega
  have z := popDrop (P:=fun _=>True) (Q:=R) (l:=4*a+(a-c)+3) (r:=5*a) (x:=4*a+(a-c)+v)
    (by omega) (by omega) trivial (by intro z l u;rw [t _ (by omega),true_and];omega)
  rw [popfull (fun _ _ _=>trivial)] at z
  omega

theorem outerHigh (s : Params a c r m) (h : 10≤m) (w : 3*m≤r)
    (l : 4*a-m≤x) (u : x<4*a-1) :
    Loss a c off (clip (5*a) (duo a c (bare a c) x (3*a+m))) := by
  have := s.cm;have :=s.length;have :=s.em
  have sz := bounds s h w
  let R := clip (5*a) (duo a c (bare a c) x (3*a+m))
  have t (z) : R z ↔ Physical.Board a c z ∧ z<4*a+m ∧ z≠x ∧ z≠3*a+m ∧ z≠4*a+2 := by
    unfold R clip duo cut D bare board nil
    by_cases p:Physical.Board a c z <;>simp [p] <;> omega
  have f : Room a c (3*a) R := by
    refine frontRoom sz.region (by omega) ⟨fun _ p=>((t _).mp p).1,?_,?_⟩
    · intro z a b;rw [t];exact ⟨b,by omega⟩
    intro z p y b d;have :=(t z).mp p;rw [t];unfold D at d; exact ⟨b,by omega⟩
  have ph (z) (d : 2*a≤z) : Physical.Board a c z := by
    rw [show z=2*a+(z-2*a) by omega];exact fullAfter sz.region (by omega) _
  refine Narrow.double (P:=R) (i:=m) (j:=x-3*a) sz f (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · intro z b
    rw [t,t,and_iff_right (ph _ (by omega)),and_iff_right (ph _ (by omega))];omega
  · intro z b;have :=(t _).mp b;omega
  have d := popDrop (P:=fun _=>True) (Q:=R) (l:=4*a+1) (r:=4*a+m) (x:=4*a+2)
    (by omega) (by omega) trivial (by
      intro z l u;rw [t, and_iff_right (ph _ (by omega)),true_and];omega)
  rw [popfull (fun _ _ _=>trivial)] at d;omega

#print axioms innerTwo
#print axioms outerHigh

end
end Screen.DuoPass.Y

