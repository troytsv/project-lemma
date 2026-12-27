import FanFifthBase
import EdgeFifthSync
namespace Screen.DuoPass.FanFifth
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

theorem size (s : Params a c r m) (h : 10≤m) : Size a c (a-c) m := by
  have := s.cm;have := s.length;have := s.away;have := s.even;have := s.em
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem room (s : Params a c r m) (h : 10≤m) (e : joints m u v)
    (l : 4*a-m≤x) (b : 3*a≤y) :
    Room a c (3*a) (cut a c (ext a c m u v x) y) := by
  have := s.cm;have := s.length;have := s.away
  have g := (strandClosed s h e).valid
  have p : Front a c (Physical.Board a c) (3*a) (upon a c (strand a m u v)) :=
    ⟨g.1,fun _ v p=>g.2.1 _ (by omega) p,g.2.2⟩
  exact frontRoom (complete s) (by omega) (Front.cutAt
    (shorten (Front.cutAt p (by omega)) (by omega)) b)

theorem before (s : Params a c r m) (h : 10≤m)
    (e : joints m u v) (l : 4*a-m≤x) (b : x<4*a-1) :
    ¬Loss a c off (ext a c m u v x) := by
  have := s.cm;have := s.length;have := s.away;have := s.em
  have w := e;unfold joints at w
  let y := 3*a+(m+1)
  let R := cut a c (ext a c m u v x) y
  have py : ext a c m u v x y :=
    occupied s (by unfold strand y;omega) (by unfold y;omega) (by unfold y;omega)
      (by unfold D y;omega)
  have g : Room a c (3*a) R := room s h e l (by unfold y;omega)
  have shape (z) (u0 : 2*a≤z) :
      R z ↔ (z<4*a ∧ z≠x ∧ z≠y) ∨ (4*a≤z ∧ z≤4*a+m ∧ z≠4*a+2 ∧ z≠4*a+u) := by
    have p : Physical.Board a c z := by
      rw [show z=2*a+(z-2*a) by omega]
      exact fullAfter (complete s) (by omega) _
    unfold R ext clip cut upon strand D y
    simp only [p,and_true];omega
  have q : pop R (4*a+1) (4*a+(a-c)+2)%2=0 := by
    let T := fun z => 4*a<z ∧ z≤4*a+m
    let V := fun z => T z ∧ z≠4*a+2
    have d := popDrop (P:=T) (Q:=V) (l:=4*a+1) (r:=4*a+(a-c)+2)
      (x:=4*a+2) (by omega) (by omega) (by unfold T;omega) (by intros;rfl)
    have f := popDrop (P:=V) (Q:=R) (l:=4*a+1) (r:=4*a+(a-c)+2)
      (x:=4*a+u) (by omega) (by omega) (by unfold V T;omega) (by
        intro z l _;rw [shape _ (by omega)];unfold V T;omega)
    rw [Rim.popAdd T (j:=4*a+m+1) (by omega) (by omega),popfull
      (r:=4*a+m+1) (by intros;unfold T;omega),
      pop0 (l:=4*a+m+1) (by intros;unfold T;omega)] at d
    omega
  intro t
  apply (recursion.mp t).2
  refine ⟨_,py,EdgeFifth.synced (P:=R) (i:=x-3*a) (j:=m+1) (size s h) s.em (by omega)
    (by omega) (by omega) (.inr (by omega)) (by omega) (by omega) ?_ g ?_ ?_ ?_ q⟩
  · intro P p a0 x k
    have r : Room a c (3*a+m) P := by
      refine ⟨p.toReady,?_⟩
      intro z l u
      by_cases d : z<3*a
      · exact p.haveAt _ l d
      rw [show z=3*a+(z-3*a) by omega];apply (a0 _ (by omega)).mpr;omega
    exact CoastPass.initial (size s h) s.em r (by omega) k
  · intro z l;rw [shape _ (by omega),shape _ (by omega)]
    unfold y;omega
  · intro z p;by_cases b : 2*a≤z
    · have := (shape _ b).mp p;omega
    omega
  rw [shape _ (by omega),shape _ (by omega)];unfold y;omega

#print axioms before
end
end Screen.DuoPass.FanFifth
