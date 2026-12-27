import NearLineMiddlePassSkew
namespace NearPass.Table
open Interval NearRim Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name
variable {n : Name}

theorem State.tilt (s : Size a c) (v : State a c n P)
    (l : 0<i) (u : i<c-2) (e : i%2=0) (w : suffix a c P i%2=0) :
    goodAt a c off (cut a c P (a+i)) (a+(i-1)) := by
  have := s.width;have := s.offset;have := s.even
  let Q := duo a c P (a+i) (a+(i-1))
  have kk : k a c=a+1-c := rfl
  have b : ∀ z, a≤z → z<2*a → (Q z ↔ z≠a+i ∧ z≠a+(i-1)) := by
    intro z j r
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (v.prefixC _ j (by omega))]
  have c₀ : ∀ z, 2*a≤z → z<2*a+k a c → (Q z ↔ z<2*a+(i-1)) := by
    intro z j r
    unfold Q;rw [duoEq,and_iff_right (v.prefixC _ (by omega) (by omega))]
    unfold D;omega
  have high : ∀ z, 2*a+k a c≤z → z<3*a → (Q z ↔ P z ∧ 2*a+k a c+i≤z) := by
    intro z j r
    unfold Q;rw [duoEq]
    apply and_congr_right
    intro _;unfold D;omega
  have up : ∀ z, Q z → z<3*a+(i-1) := by
    intro z p
    have := p.2;unfold D at this;omega
  have d : ∀ z, 3*a<z → z<3*a+(c-3) → (Q z ↔ z<3*a+(i-1)) := by
    intro z j r
    unfold Q;rw [duoEq,and_iff_right (v.prefixD _ j (by omega) (by omega))]
    unfold D;omega
  refine ⟨survives (v.prefixC _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply shifted s (P:=Q) (duoFrame v.toFrame (by omega) (by omega))
    ((b _ (by omega) (by omega)).mpr (by omega)) _
    (fun _ _ _=>(b _ (by omega) (by omega)).mpr (by omega))
    ((c₀ _ (by omega) (by omega)).mpr (by omega))
    _ _ _ _ (fun p=>by have := v.single s u e p.1.1;omega) _ (fun _ p=>by have := up _ p;omega)
  · intro z j r o
    rw [b _ (by omega) (by omega),b _ (by omega) (by omega)]
    omega
  · intro z j r o
    rw [c₀ _ (by omega) (by omega),c₀ _ (by omega) (by omega)]
    omega
  · intro z j r p;have := (c₀ _ (by omega) (by omega)).mp p;omega
  · unfold Hall.F
    rw [Gap.add _ (j:=2*a+k a c+i) (by omega) (by omega),
      pop0 (l:=2*a+k a c) (r:=2*a+k a c+i) (by
        intro z j r p;have := (high z j (by omega)).mp p;omega),Nat.zero_add]
    unfold suffix at w
    rw [popEq (Q:=P) (by intro z j r;rw [high z (by omega) r];exact and_iff_left j)]
    exact w
  · intro x y l p t q
    have := (c₀ _ (by omega) (by omega)).mp p
    have := (high _ (by omega) (by omega)).mp q
    omega
  intro z j r o
  rw [d _ (by omega) (by omega),d _ (by omega) (by omega)];omega

theorem State.normal (s : Size a c) (v : State a c n P)
    (l : 0<i) (u : i≤c-2) (e : i%2=0) :
    ¬goodAt a c off P (a+i) := by
  have := s.width;have := s.offset;have := s.even
  by_cases w : suffix a c P i%2=1
  · exact refute (v.skew s l u e w)
  by_cases t : i<c-2
  · exact refute (v.tilt s l t e (by omega))
  have m : i=c-2 := by omega
  subst i
  by_cases d : (flags n).x=false
  · exact refute (v.byD s (i:=1) (by omega) (by omega) d).1
  apply False.elim;apply w
  unfold suffix k
  rw [popSingle (by omega) (by omega) (v.pin.2.2.1.mpr (by simp_all)) (by intros;omega)]

end
end NearPass.Table
