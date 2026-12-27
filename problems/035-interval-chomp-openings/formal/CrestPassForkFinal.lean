import CrestPassForkGate
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Fork
open Dawn


theorem parityX (s : Bounds a c k m) (h : Desk a c 1 P) (z : ¬P (4*a+k+3))
    (v : Flag a k P) : pop P (4*a+3) (4*a+k+3)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have e:=h.even;have :=v.resolve_left z
  rw [Rim.popAdd _ (j:=4*a+k+3) (by omega) (by omega)] at e;omega

theorem finalH (s : Bounds a c k m) (h : Desk a c 1 P)
    (v : Flag a k P) (z : ¬P (4*a+k+3)) (e : headCount a k m P%2=0) :
    ¬goodAt a c off P (3*a+(k+m)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R:=cut a c P (3*a+(k+m))
  have cap (y) (p : R y) (l : 4*a≤y) :
      4*a<y ∧ y≠4*a+2 ∧ y≠4*a+k+3 ∧ y<4*a+k+m := by
    have :=h.stop _ p.1
    have t:=p.2;unfold D at t
    have g : y≠4*a+k+3:=by intro q;subst y;exact z p.1
    by_cases b : y<4*a+3
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
      have :=(h.small _ (by omega)).mp p.1;omega
    omega
  rintro ⟨_,l⟩
  refine Gate.win s (P:=R) ⟨⟨h.f.toReady.keep s.toSize (by omega),
    fun j l u=>⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩⟩,?_,cap,
    ⟨(h.small _ (by omega)).mpr rfl,by unfold D;omega⟩,?_,?_⟩ l
  · intro j u;unfold R cut;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold D;omega
  · have p:=parityX s h z v
    unfold xs
    rw [Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),popSingle
      (by omega : 4*a+1≤4*a+1) (by omega)
      ⟨(h.small _ (by omega)).mpr rfl,by unfold D;omega⟩
      (by intro y l u p;have :=cap _ p (by omega);omega),
      popEq (Q:=P) (by intro y l u;unfold R cut;apply and_iff_left;unfold D;omega),
      show 4*a+(k+3)=4*a+k+3 by omega];omega
  unfold headCount at e
  rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),
    pop0 (by intro y l u;rw [show y=4*a+k+3 by omega];exact z),Nat.zero_add] at e
  unfold tail
  rw [Rim.popAdd _ (j:=4*a+k+m) (by omega) (by omega),
    pop0 (l:=4*a+k+m) (by intro y l u p;have :=cap _ p (by omega);omega),
    Nat.add_zero,popEq (Q:=P) (by intro y l u;unfold R cut;apply and_iff_left;unfold D;omega)]
  exact e

#print axioms finalH
end Fork

end
end Screen.DuoPass.FifthHigh
