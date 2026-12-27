import ArchSpanWing
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Wing.outside (s : Data a c k n) (h : Wing a c k n P) (l : lo a k≤x)
    (d : x≤hi a) (p : P x) (v₀ : P (hi a))
    (u : w a k (cut a c P x)%2=1) (ih : Again a c (Wing a c k n) P) :
    ¬goodAt a c off P x := by
  have :=s.ranges
  obtain ⟨t,z,v,r,g,o,f,m,e,j,b⟩:=h.band
  have z₀:=m.mp v₀
  have w₁:=bandCount v r g j
  have key₀:=(takeV s.toSize l d p).2.2.1
  have f₀ : x<z:=by
    apply Nat.lt_of_not_ge;intro zz
    have eq:w a k (cut a c P x)=w a k P:=by
      apply popEq;intro i a₁ a₂
      have l₁:=key₀ (i-a) (by omega) (by omega)
      have l₂:=j (i-a) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at l₁ l₂
      rw [l₁,l₂];omega
    omega
  obtain ⟨i,u₁⟩:=pickW u
  have :=u₁.low;have :=u₁.high
  have :=(key₀ _ u₁.low (by omega)).mp u₁.on
  have q:=prior s.toSize (floorStep s h.toRoom l).toReady u₁.on (Nat.le_refl _) u₁.low (by omega)
  apply retaliate q
  apply ih _ _ p
  refine ⟨shared2 s h.toRoom l (Nat.le_refl _),?_,?_,?_,?_,lo a k,lo a k,
    Nat.le_refl _,Nat.le_refl _,by omega,by omega,by omega,?_,fun _=>rfl,?_,?_⟩
  · have :=h.lc;rw [leftCount s] at this
    have :=drop2 l (by omega : x<hi a+1) (Nat.le_refl _) (by omega) (by omega) p q
    rw [leftCount s];omega
  · obtain ⟨_,d₁⟩:=lowerStroke s l d p
    obtain ⟨_,d₂⟩:=lowerStroke s (Nat.le_refl _) (by omega) q
    unfold duo;rw [d₂,d₁];exact h.uc
  · refine ⟨?_,?_⟩
    · have eq:pop (duo a c P x (lo a k)) (hi a+a) (lo a k+2*a)=pop P (hi a+a) (lo a k+2*a):=by
        apply popEq;intro i u d;rw [duo_eq];apply and_iff_left_of_imp
        intro pp;have :=b i u pp;unfold Gone D;omega
      rw [eq];exact h.pair.1
    · rw [pop0 (fun i u _ e=>e.2 (by unfold D;omega))]
  · intro i r w
    exact ⟨⟨h.clear i r w,by unfold D;omega⟩,by unfold D;omega⟩
  · exact iff_of_true ⟨⟨v₀,by unfold D;omega⟩,by unfold D;omega⟩ (by omega)
  · intro i r w;apply iff_of_false _ (by omega)
    exact fun e=>e.2 (by unfold D;omega)
  intro i l p;have :=b _ l p.1.1;omega
#print axioms Wing.outside
end Span
end
end Current.Wide.Arch

