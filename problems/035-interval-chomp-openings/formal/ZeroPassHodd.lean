import ZeroPassHBoth
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead ZeroRead.Spur

theorem hOddAnswer (s : Bounds a c k m) (h : Desk a c 1 P)
    (l : 5≤i) (u : i<m) (e : i%2=1) (b0 : 3≤b) (b1 : b≤4)
    (q : pop P (4*a+3) (4*a+k+b)%2=0) :
    Answer a c P (3*a+(k+i)) (3*a+(k+b)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P (3*a+(k+i)) (3*a+(k+b))
  have f : Room a c (3*a) P :=⟨h.f.toReady,fun z l u=>h.f.haveAt z l (by omega)⟩
  have g:=h.f.haveAt (3*a+(k+i)) (by omega) (by omega)
  have v : cut a c P (3*a+(k+i)) (3*a+(k+b)) :=
    ⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
  refine ⟨g,v,Station.loss (i:=i) (P:=R) s ⟨holdDuo s f (by omega) (by omega),
    by omega,by omega,fun p=>p.1.2 (.inl rfl),
    fun t l z=>⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
    fun t z=>⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
    iff_of_true ⟨⟨(h.small 1 (by omega)).mpr rfl,by unfold D;omega⟩,by unfold D;omega⟩ e,?_,?_,?_⟩⟩
  · intro x r j
    have :=h.stop _ r.1.1;have d:=r.2;unfold D at d
    by_cases hi : 4*a+3≤x
    · omega
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le j
    have :=(h.small t (by omega)).mp r.1.1;omega
  · have z : ¬P (4*a):=fun y=>by have :=(h.small 0 (by omega)).mp y;omega
    have w : CrestPass.hole a P a:=by unfold CrestPass.hole;rw [show 3*a+a=4*a by omega];exact z
    unfold R duo hs
    rw [←Narrow.toggle (by omega) (by omega) v c,←Narrow.toggle (by omega) (by omega) g c,
      grow _ (by omega),bit1 w,pop0 (fun t _ u z=>z (h.f.haveAt _ (by omega) (by omega)))]
    omega
  rw [Rim.popAdd _ (j:=4*a+k+b) (by omega) (by omega),
    pop0 (P:=R) (l:=4*a+k+b) (r:=5*a) (fun z l u g=>g.2 (by unfold D;omega)),
    Nat.add_zero]
  have eq : pop R (4*a+3) (4*a+k+b) = pop P (4*a+3) (4*a+k+b) := by
    apply popEq;intro z l u;unfold R;rw [duo_eq,and_iff_left (by unfold Gone D;omega)]
  rw [eq];exact q

theorem hOdd (s : Bounds a c k m) (h : Desk a c 1 P) (l : 5≤i) (u : i<m)
    (e : i%2=1) (y : P (4*a+k+3)) (_v : pop P (4*a+k+3) (4*a+k+i)%2=0) :
    ¬goodAt a c off P (3*a+(k+i)) := by
  by_cases z : pop P (4*a+3) (4*a+k+3)%2=0
  · exact (hOddAnswer s h l u e (by omega) (by omega) z).reject
  have q : pop P (4*a+3) (4*a+k+4)%2=0 := by
    rw [show 4*a+k+4=4*a+k+3+1 by omega,grow _ (by omega),bit1 y];omega
  exact (hOddAnswer s h l u e (by omega) (by omega) q).reject
#print axioms hOdd

end
end Screen.DuoPass.FifthHigh
