import CCoveJoin
import CCoveLayout
import CCoveMap
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

theorem cove (s : Size a p n g) (en : n%2=0) (ep : p%2=0) (b : mode p t j) :
    Loss a (p+4) (EvenCut.earlier a (p+4)) (target a p t j) := by
  have m := layout (t:=t) (j:=j) s
  refine Pins.verify (n:=3*a) (certificate s en ep b) start initial keySkip
    (m.order s) (m.full s) ?_ (checkRead s) ?_ (withinTarget s b)
  · have := s.left
    unfold canvas;omega
  intro d u
  obtain ⟨_,f,_⟩ := m.entry u
  exact f.matching s b

theorem both (s : EvenCut.Size a p) (b : mode (p-4) t j) :
    Loss a p (EvenCut.earlier a p) (target a (p-4) t j) := by
  have := s.offset;have := s.wide;have := s.aEven;have := s.cEven
  let k := p-4
  let n := a-3*k-4
  have e : Size a k n (n+k+1) := by
    unfold n k;constructor <;> omega
  have r := cove e (by unfold n k;omega) (by unfold k;omega) b
  change Loss a p _ (target a k t j)
  rwa [show k+4=p by unfold k;omega] at r

theorem ridge (s : EvenCut.Size a p) (j : Nat) (u : 2≤j) (v : j+6≤p) (e : j%2=0) :
    EvenCut.afterTwo a p (a-3) (a+j) := by
  have := s.offset
  have q := both (j:=j) (t:=0) s (.inl ⟨rfl,u,by omega,e⟩)
  simp only [target,ite_true,show p-4+4=p by omega] at q
  exact q

theorem notch (s : EvenCut.Size a p) (t : Nat) (u : 1≤t) (v : t≤2) :
    EvenCut.afterTwo a p (a-t) (3*a+1-p-t) := by
  have := s.offset;have := s.wide
  have q := both (j:=0) (t:=t) s (.inr (by omega))
  rw [target,ite_eq_right (show t≠0 by omega),show p-4+4=p by omega,
    show 3*a-(p-4)-3-t=3*a+1-p-t by omega] at q
  exact q
#print axioms ridge
#print axioms notch
end
end Current.Cove
