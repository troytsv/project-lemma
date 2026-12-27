import DuoPassWetMatch
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers



open FifthHigh Narrow

namespace High
variable {h g : Nat}

variable (s:Bounds a c k m) (p:Flood a c k m g h t P)
include s p

theorem Flood.rise (l:3*a<x) (u:x<4*a) (px:P x)
    (ev:ys a k (cut a c P x)%2=1) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u;have :=p.w;have :=p.t0;have :=p.t1
  have a₁ : ¬(3*a+m<x ∧ x≤3*a+k):=by
    intro t;unfold ys at ev
    rw [pop0 (by intro z b d q;exact q.2 (by unfold D;omega))] at ev;omega
  have a₂ : x≠3*a+3 ∧ x≠3*a+4 ∧ x≠4*a-2 := by
    apply Classical.byContradiction;intro w
    have z:ys a k (cut a c P x)=ys a k P:=by
      apply popEq;intro z l u;apply and_iff_left_of_imp;intro q
      have :=p.cap _ q (by omega);unfold D;omega
    have :=p.ev;omega
  by_cases c₀:t≠3
  · let R:=duo a c P x (3*a+(m+1))
    have q (z) (u:z≤a) :
        R (3*a+z)↔z≠1 ∧ z≠2 ∧ z≠t ∧ z≠g ∧ z≠k+h ∧ z≠k+m ∧ 3*a+z≠x ∧ z≠m+1:=by
      unfold R;rw [duo_eq,p.q z u];unfold Gone D;omega
    have v:=(p.q (m+1) (by omega)).mpr (by omega)
    apply Answer.reject (y:=3*a+(m+1))
    refine ⟨px,⟨v,by unfold D;omega⟩,firstOdd (P:=R) (j:=3) s
      (CrestPass.kept s.toSize p.f (by omega) (by omega))
      ((q 0 (by omega)).mpr (by omega)) (by rw [q _ (by omega)];omega)
      ((q _ (by omega)).mpr (by omega)) (by rw [show 4*a=3*a+a by omega,q _ (by omega)];omega)
      (by rw [q _ (by omega)];omega) ?_
      (Narrow.two l (by omega) (by omega) (by omega) px v (by omega) p.debt c)
      ⟨by omega,rfl,(q _ (by omega)).mpr (by omega),
       by intro z b d;rw [q _ (by omega)];omega⟩ (by omega) ?_⟩
    · intro z b;apply Nat.le_of_not_gt;intro d;have :=p.cap _ b.1.1 d
      exact b.2 (by unfold D;omega)
    intro y
    by_cases b:y=3*a+k
    · exact ⟨k-1,by omega,by omega,by omega,(q _ (by omega)).mpr (by omega)⟩
    exact ⟨k,by omega,by omega,by omega,(q _ (by omega)).mpr (by omega)⟩
  let R:=duo a c P x (4*a-2)
  have q (z) (u:z≤a) :
      R (3*a+z)↔z≠1 ∧ z≠2 ∧ z≠t ∧ z≠g ∧ z≠k+h ∧ z≠k+m ∧ 3*a+z≠x ∧ z≠k+(m-1):=by
    unfold R;rw [duo_eq,p.q z u];unfold Gone D;omega
  have v:P (4*a-2):=by rw [show 4*a-2=3*a+(k+(m-1)) by omega,p.q _ (by omega)];omega
  apply Answer.reject (y:=4*a-2)
  refine ⟨px,⟨v,by unfold D;omega⟩,Slant.Main.loss (P:=R) s
    ⟨⟨CrestPass.kept s.toSize p.f (by omega) (by omega),
      (q 0 (by omega)).mpr (by omega),(by rw [q _ (by omega)];omega),
      (fun z l u=>(q _ (by omega)).mpr (by omega)),
      (by rw [show 4*a=3*a+a by omega,q _ (by omega)];omega),
      (by intro z b d;rw [q _ (by omega)];omega),
      (by intro z b d;have :=p.cap _ b.1.1 d;omega)⟩,
      Narrow.two l (by omega) (by omega) (by omega) px v (by omega) p.debt c,?_,?_⟩
    (Slant.last s)⟩
  · unfold ys
    rw [popEq (Q:=cut a c P x)]
    · exact ev
    intro z l u;unfold R duo;apply and_iff_left_of_imp;intro b
    have :=p.cap _ b.1 (by omega);unfold D;omega
  exact ⟨4,rfl,by omega,(q _ (by omega)).mpr (by omega),by intro z b d;rw [q _ (by omega)];omega⟩
#print axioms Flood.rise
end High
end
end Screen.DuoPass.Film
