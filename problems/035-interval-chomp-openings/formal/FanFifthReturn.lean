import FanFifthDrop
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
theorem beginSide (s : Bounds a c k m) (p : Split a c k m i P) : Start a c k m i P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.d
  refine ⟨⟨p.f,by omega,by omega,?_,?_,?_,?_,p.stop,p.left⟩,p.d,p.right⟩
  · intros;unfold mark;omega
  · intros;unfold mark;omega
  · rw [popSingle (P:=mark i) (l:=2) (r:=k+m-2) (x:=i) (by omega) (by omega) rfl (fun _ _ _ e=>e)]
  intro z g;rw [p.q z g];simp only [mark,p.top,and_true];omega

theorem Start.close (s : Bounds a c k m) (w : Start a c k m i P) (g:evenSide a c k m)
    (h:¬P (4*a+k+m-1)) (p:P (4*a)) :
    Answer a c P (3*a+(k+m-1)) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=w.d
  let R:=duo a c P (3*a+(k+m-1)) (4*a)
  have b:¬R (4*a):=fun v=>v.2 (.inl rfl)
  refine ⟨(w.shape s (by omega)).mpr ⟨by omega,.inr ⟨rfl,p⟩⟩,⟨p,by unfold D;omega⟩,
    Start.rest (i:=i) (P:=R) s ⟨⟨kept s.toSize w.f (by omega) (by omega),w.lo,w.hi,w.clear,
      w.none,w.par,?_,fun _ v=>w.b _ v.1.1,?_⟩,w.d,?_⟩ g b⟩
  · intro z g;simp only [b,and_false,or_false]
    unfold R duo cut D;rw [w.q z g];simp only [mark,p,and_true];omega
  · rw [popEq (Q:=P)];exact w.e
    intro z l u;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
  rw [popEq (Q:=P)];exact w.right
  intro z l u;by_cases t:z=4*a+k+m-1
  · subst z;exact iff_of_false (fun v=>h v.1.1) h
  exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩

theorem splitLaw (s : Bounds a c k m) (e : evenSide a c k m) (o : oddSide a c k m) :
    SideLaw a c k m := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  apply sides s
  intro i P p j l u h
  have w:=beginSide s p
  by_cases b:j<i
  · exact (w.early s e l b).reject
  by_cases v:j=k+m-1
  · subst j
    by_cases y:P (4*a+k+m-1)
    · exact (w.last s o y p.top).reject
    exact (w.close s e y p.top).reject
  exact high s w.toMidBase w.d (by omega) (by omega)

#print axioms splitLaw
end
end Screen.DuoPass.FanFifth
