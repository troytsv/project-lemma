import NearLineMiddlePassMidD
import NearLineMiddlePassOrigin
import NearLineMiddleAnchorShift
namespace NearPass.Table
open Interval NearRim Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name
variable {n : Name}

theorem State.bRow (s : Size a c) (v : State a c n P) : rowBC a c P :=
  fun _ h j=>v.prefixC _ h (by have := s.width;have := s.offset;omega)

theorem State.bHit (s : Size a c) (v : State a c n P) (l : i<a) (u : 2*a≤x) :
    ∀ j, j<a → (duo a c P (a+i) x (a+j) ↔ j≠i) := by
  have := s.width;have := s.offset
  intro j r;rw [duoBefore (by omega) (by omega)]
  exact ⟨by omega,fun d=>⟨v.prefixC _ (by omega) (by omega),by omega⟩⟩

def suffix (a c : Nat) (P : Board) (i : Nat) := pop P (2*a+k a c+i) (3*a)

theorem State.skew (s : Size a c) (v : State a c n P)
    (l : 0<i) (u : i≤c-2) (e : i%2=0) (w : suffix a c P i%2=1) :
    goodAt a c off (cut a c P (a+i)) (2*a) := by
  have := s.width;have := s.offset; have := s.even
  let Q := duo a c P (a+i) (2*a)
  have kk : k a c=a+1-c := rfl
  have low : ∀ z, 2*a<z → z<2*a+i → Q z := fun z j r=>
    ⟨⟨v.prefixC _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have high : pop Q (2*a+k a c+i) (3*a)=suffix a c P i := by
    apply popEq
    intro z j r
    exact ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have shape : ∀ z, Q z → 2*a≤z → (2*a<z ∧ z<2*a+i) ∨ (2*a+k a c+i≤z ∧ z<3*a) := by
    intro z p d
    have := p.1.2;have := p.2;unfold D at *;omega
  refine ⟨survives (v.prefixC _ (by omega) (by omega)) (by omega) (by omega),
    (common s).one (duoFrame v.toFrame (by omega) (by omega)) l u (v.bHit s (by omega)
      (by omega)) shape ?_ ?_⟩
  · change T a Q a%2=0
    unfold T
    rw [show 2*a+a=3*a by omega,Gap.add _ (j:=2*a+1) (by omega) (by omega),
      Gap.add _ (l:=2*a+1) (j:=2*a+i) (by omega) (by omega),
      Gap.add _ (l:=2*a+i) (j:=2*a+k a c+i) (by omega) (by omega),
      pop0 (l:=2*a) (r:=2*a+1) (by intro z i j p;have := shape _ p i;omega),
      popfull (l:=2*a+1) (r:=2*a+i) (fun z k j=>low _ (by omega) j),
      pop0 (l:=2*a+i) (r:=2*a+k a c+i) (by intro z i j p;have := shape _ p (by omega);omega),high]
    omega
  refine ⟨fun j=>j-1,?_⟩
  dsimp only
  intro j d r _ h
  refine ⟨by omega,by omega,low _ (by omega) (by omega),?_⟩
  intro t u v _ w h;omega

theorem State.single (_s : Size a c) (v : State a c n P) (_l : i<c-2) (_e : i%2=0)
    (o : P (3*a)) : suffix a c P i%2=1 := by
  have g := v.pin.2.2.2.1.mp o
  cases n <;> contradiction

theorem shifted (s : Size a c) : ShiftedLaw a c := by
  have h := common s
  intro P f
  exact Anchor.shifted s (lowLaw s) h.high h.hall (protectedLaw s (lowLaw s) h.high h.hall)
    (originLaw s (lowLaw s) h.high) f

end
end NearPass.Table
