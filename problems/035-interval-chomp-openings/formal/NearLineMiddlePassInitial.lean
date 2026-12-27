import NearLineMiddlePassLastWin
import NearLineMiddleHallBandSpec
import NearLineMiddleHighABandSpec
import NearLineMiddleProtectedSpec
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Zone (a c : Nat) (P : Board) extends Frame a c P where
  C : ∀ z, a≤z → z<3*a-3 → P z
  fourth : ∀ z, 3*a<z → z<4*a-3 → P z

theorem Zone.b (s : Size a c) (f : Zone a c P) : rowBC a c P := by
  have := s.width;have := s.offset
  exact fun z l u=>f.C z l (by omega)

theorem Zone.b0 (s : Size a c) (f : Zone a c P) :
    goodAt a c off (cut a c P a) 2 := by
  have := s.width;have := s.offset;have := s.even
  let Q := cut a c P a
  have u : U a Q 2=1 := by
    apply popSingle (by omega) (by omega) (show Q (a+1) from
      survives (f.C _ (by omega) (by omega)) (by omega) (by omega))
    intro z d r w;have := w.2;unfold D at this;omega
  have h : H a c Q 2%2=1 := by
    unfold H k
    rw [popfull (by intro z l r;exact ⟨f.C _ (by omega) (by omega),by unfold D;omega⟩)]
    omega
  have t : T a Q 2=0 := pop0 (by intro z l r v;apply v.2;unfold D;omega)
  have v : MinB a Q 1 := by
    refine ⟨survives (f.C _ (by omega) (by omega)) (by omega) (by omega),?_⟩
    intro z d p;apply p.2;unfold D;omega
  exact (lowLaw s _ (f.toFrame.keep (Nat.le_refl a)) 2 (by omega)).mpr
    ⟨by rw [show U a (cut a c P a) 2=1 from u],h,.inl ⟨t,1,by omega,v,rfl⟩⟩

theorem Zone.hitB (s : Size a c) (f : Zone a c P) (v : x<a)
    (l : 2*a≤y)  :
    ∀ i, i<a → (duo a c P (a+x) y (a+i) ↔ i≠x) := by
  have := s.width;have := s.offset
  intro i t;rw [duoBefore (by omega) (by omega)]
  exact ⟨by omega,fun k=>⟨f.C _ (by omega) (by omega),by omega⟩⟩

theorem Zone.evenB (s : Size a c) (law : BandOneLaw a c) (f : Zone a c P)
    (l : 1≤y) (u : y≤c-2) (e : y%2=0)
    (w : ∀ z, 2*a+k a c+y≤z → z<3*a → P z) :
    goodAt a c off (cut a c P (a+y)) (2*a) := by
  have := s.width;have := s.offset;have := s.even
  let Q := duo a c P (a+y) (2*a)
  have kk : k a c=a+1-c := rfl
  have low : ∀ z, 2*a<z → z<2*a+y → Q z := fun z i j=>
    ⟨⟨f.C _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have high : ∀ z, 2*a+k a c+y≤z → z<3*a → Q z := fun z i j=>
    ⟨⟨w _ i j,by unfold D;omega⟩,by unfold D;omega⟩
  have shape : ∀ z, Q z → 2*a≤z → (2*a<z ∧ z<2*a+y) ∨ (2*a+k a c+y≤z ∧ z<3*a) := by
    intro z p d
    have := p.1.2;have := p.2;unfold D at *;omega
  refine ⟨survives (f.C _ (by omega) (by omega)) (by omega) (by omega),
    law (duoFrame f.toFrame (by omega) (by omega)) l u (f.hitB s (by omega)
      (by omega)) shape ?_ ?_⟩
  · change T a Q a%2=0
    unfold T
    rw [Gap.add _ (j:=2*a+1) (by omega) (by omega),
      Gap.add _ (l:=2*a+1) (j:=2*a+y) (by omega) (by omega),
      Gap.add _ (l:=2*a+y) (j:=2*a+k a c+y) (by omega) (by omega),
      pop0 (l:=2*a) (r:=2*a+1) (by intro z i j p;have := shape _ p i;omega),
      popfull (l:=2*a+1) (r:=2*a+y) (fun z i j=>low _ (by omega) j),
      pop0 (l:=2*a+y) (r:=2*a+k a c+y) (by intro z i j p;have := shape _ p (by omega);omega),
      popfull (l:=2*a+k a c+y) (fun z i j=>high _ i (by omega))]
    omega
  refine ⟨fun i=>i-1,?_⟩
  dsimp only
  intro i d r _ h
  refine ⟨by omega,by omega,low _ (by omega) (by omega),?_⟩
  intro j u v _ w h;omega

end
end NearPass.Band
