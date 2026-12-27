import NearLineMiddlePassTableB
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Core (a c i : Nat) (P : Board) extends Frame a c P where
  lo : k a c-1≤i
  hi : i≤a-4
  odd : i%2=1
  fullB : ∀ x, a≤x → x<2*a → P x
  fullC : ∀ x, 2*a≤x → x<3*a-3 → (P x ↔ x≠2*a+i)
  fullD : ∀ x, 3*a+(c-1)≤x → x<3*a+i → (i=a-4 → x<3*a+i-1) → P x

def trial (a c : Nat) (P : Board) (z : Nat) := cut a c P (a+z)
def finish (a c : Nat) (P : Board) (z x : Nat) := duo a c P (a+z) x

theorem Core.long (s : Size a c) (f : Core a c i P) : 2*(c-1)<i := by
  have := s.width;have := s.offset;have := f.lo;unfold k at this;omega

theorem Core.row (s : Size a c) (f : Core a c i P) : rowBC a c P := by
  have := s.width;have := s.offset;have := f.long s
  intro x j t
  by_cases g : x<2*a
  · exact f.fullB x j g
  exact (f.fullC x (by omega) (by omega)).mpr (by omega)

theorem Core.noD (s : Size a c) (f : Core a c i P)
    (g : P x) (_l : 3*a≤x) (r : x<4*a) : x<3*a+i := by
  have := s.width;have := s.offset;have := f.hi;have := f.long s
  by_cases t : x<3*a+i
  · exact t
  have q := f.field.2.2 x g (2*a+i) (.inr (by omega)) (by unfold D;omega)
  exact False.elim (((f.fullC _ (by omega) (by omega)).mp q) rfl)

theorem Core.span (s : Size a c) (f : Core a c i P)
    (l : (c-2)+(c-1)≤z) (r : z≤a-3) (p : trial a c P z x) :
    x<2*a+z ∨ 3*a+(z-(c-1))≤x ∧ x<3*a+z ∧ x<3*a+i := by
  have := s.width;have := s.offset
  have := p.2;unfold D at this
  by_cases j : x<2*a+z
  · exact .inl j
  exact .inr ⟨by omega,by omega,f.noD s p.1 (by omega) (by omega)⟩

theorem Core.trialC (s : Size a c) (f : Core a c i P)
    (l : (c-2)+(c-1)≤z) (r : z≤a-3) (j : 2*a≤x) (u : x<3*a) :
    trial a c P z x ↔ x<2*a+z ∧ x≠2*a+i := by
  have := s.width;have := s.offset
  constructor
  · intro p
    have := f.span s l r p
    exact ⟨by omega,(f.fullC x j (by omega)).mp p.1⟩
  exact fun t=>survives ((f.fullC _ j (by omega)).mpr t.2) (by omega) (by omega)

theorem Core.countC (s : Size a c) (f : Core a c i P)
    (l : (c-2)+(c-1)≤z) (r : z≤a-3) :
    T a (trial a c P z) a+(if i<z then 1 else 0)=z := by
  have := s.width;have := s.offset
  unfold T
  rw [Gap.add _ (j:=2*a+z) (by omega) (by omega),
    pop0 (l:=2*a+z) (by intro x j u p;have := (f.trialC s l r (by omega) (by omega)).mp p;omega),Nat.add_zero]
  split
  · have cnt := cutCount (P:=trial a c P z) (l:=2*a) (r:=2*a+z) (x:=2*a+i)
      (by omega) (by omega) (by intro x j u;rw [f.trialC s l r j (by omega)];exact and_iff_right u)
    omega
  rw [popfull (fun _ j u=>(f.trialC s l r j (by omega)).mpr (by omega))]
  omega

end
end NearPass.Fold
