import NearLineMiddlePassFar
namespace NearPass.Origin
open Interval NearRim Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def FirstB (a : Nat) (P : Board) (b : Nat) :=
  0<b ∧ P (a+b) ∧ ∀ i, 0<i → i<b → ¬P (a+i)

def Signal (a c : Nat) (P : Board) :=
  ∃ b x, x<c-1 ∧ b<x ∧ FirstB a P b ∧ b%2=1 ∧ U a P x%2=0 ∧ H a c P x%2=1

def Ready (a c : Nat) (P : Board) :=
  AtZero a c P ∧ above a P%2=1 ∧
  (F a c P%2=0 ∧ Signal a c P ∨ F a c P%2=1 ∧ ¬Signal a c P)

theorem unique (g : FirstB a P b) (h : FirstB a P i) : b=i := by
  rcases Nat.lt_trichotomy b i with j|j|j
  · exact False.elim (h.2.2 _ g.1 j g.2.1)
  · exact j
  exact False.elim (g.2.2 _ h.1 j h.2.1)

theorem bCut (s : Size a c) (p : FirstB a P b) (l : b<c-1) :
    MinB a (cut a c P a) b := by
  have := s.width; have := s.offset; have := p.1
  refine ⟨survives p.2.1 (by omega) (by omega),?_⟩
  intro j r v
  by_cases e : j=0
  · exact v.2 (.inl (by omega))
  exact p.2.2 _ (by omega) r v.1

theorem away (s : Size a c) (p : MinB a (cut a c P a) b) (l : b<c-1) : FirstB a P b := by
  have := s.width; have := s.offset
  have ne : a≠a+b := fun e => p.1.2 (.inl e)
  exact ⟨by omega,p.1.1,fun _ h r v => p.2 _ r (survives v (by omega) (by omega))⟩

theorem signalWin (s : Size a c) (ll : LowLaw a c)
    (f : AtZero a c P) (e : Signal a c P) : ¬Loss a c off (cut a c P a) := by
  have := s.width; have := s.offset
  obtain ⟨b,x,m,l,h,o,u,w⟩ := e
  have v : U a (cut a c P a) x+1=U a P x := dPop (by omega) (by omega) (by omega) f.zero
  have v' : H a c (cut a c P a) x=H a c P x := cPop (by omega) (by unfold k; omega)
  intro loss
  apply (recursion.mp loss).2
  refine ⟨x,(ll _ (f.toFrame.keep (by omega)) _ m).mpr
    ⟨by omega,by omega,.inl ⟨?_,b,l,bCut s h (by omega),o⟩⟩⟩
  exact pop0 (by intro i j r p; have := p.2; unfold D at this; omega)

theorem offFar (s : Size a c) (_f : AtZero a c P) : Far a c (cut a c P a) := by
  have := s.width; have := s.offset
  intro i p l; have := p.2; unfold D at this; unfold k; omega

theorem missing (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : AtZero a c P) (odd : above a P%2=1) (e : ¬Signal a c P) (w : F a c P%2=1) :
    ¬Loss a c off (cut a c P a) := by
  have := s.width; have := s.offset
  obtain ⟨z,l,r,p⟩ := popPoint (show F a c P ≠ 0 by omega)
  have m := (farForced s f.toFrame p l r).1
  have v := offFar s f
  have q := f.toFrame.keep (by omega : a≤a)
  have g : AFree a c (cut a c P a) := by
    apply classify s ll hl q
    · rintro x n ⟨u,h,⟨_,b,j,b',o⟩|⟨y,_⟩⟩
      · have cnt : U a (cut a c P a) x+1=U a P x := dPop (by omega) (by omega) (by omega) f.zero
        have hs : H a c (cut a c P a) x=H a c P x := cPop (by omega) (by unfold k; omega)
        exact e ⟨b,x,n,j,away s b' (by omega),o,by omega,by omega⟩
      have := v _ y (by omega); unfold k at this; omega
    intro _ _ t
    exact t.middle (c-1) (by omega) (by unfold d; omega) (survives m (by omega) (by omega))
  have k₀ : cut a c P a z := (bMove s (by omega) (by omega) (by omega) r).mpr ⟨p,by omega⟩
  have v₁ : F a c (cut a c P a)=F a c P := by
    apply popEq; intro y j t
    rw [bMove s (by omega) (by omega) (by omega) t]
    exact and_iff_left (by omega)
  have v₂ : F a c (duo a c P a z)+1=F a c (cut a c P a) := dPop (by omega) l r k₀
  have cnt : above a (cut a c P a)+1=above a P := dPop (by omega) (by omega) (by omega) f.zero
  have eq : above a (duo a c P a z)=above a (cut a c P a) := cPop (by omega) (by omega)
  apply done k₀
  apply farLoss s ll hl (q.keep (by omega)) (fun _ d => f.bound _ d.1.1) (fun _ d => v _ d.1)
    _ _ (farStep s ll hl q v g l r k₀)
  · change above a (duo a c P a z)%2=0; omega
  change F a c (duo a c P a z)%2=0; omega

#print axioms missing

end
end NearPass.Origin
