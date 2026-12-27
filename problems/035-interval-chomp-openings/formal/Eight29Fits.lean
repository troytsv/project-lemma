import Eight29Core
namespace Eight29
open Interval
set_option maxHeartbeats 0

def opt (x:Nat) (v:Word) (y:Nat) := y<x ∨ (gap (y-x) ∧ v (y-x))
structure Fits (x:Nat) (P:Board) (v:Word) : Prop where
  down : ∀ z y, free z → D 29 8 z y → P y → P z
  keep : ∀ y,P y → free y ∧ opt x v y
  gone : ∀ y,free y → opt x v y → ¬P y → ∃ z, z<y ∧ free z ∧ ¬P z ∧ D 29 8 z y

variable {x y d:Nat} {P:Board} {v:Word}

theorem Fits.low (h:Fits x P v) (l:y<x) (f:free y) : P y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    apply Classical.byContradiction; intro np
    obtain ⟨z,lt,g,p,_⟩:=h.gone y f (.inl l) np
    exact p (ih z lt (by omega) g)

theorem Fits.bound (h:Fits x P v) (p:P y) : y<x+58 := by
  have w:=(h.keep _ p).2
  unfold opt gap at w
  omega

theorem Fits.right (h:Fits x P v) (p:P (x+d)) :
    gap d ∧ v d=true ∧ free (x+d) := by
  obtain ⟨f,g⟩:=h.keep _ p
  rcases g with l|⟨g,b⟩
  · omega
  rw [Nat.add_sub_cancel_left] at g b
  exact ⟨g,b,f⟩

def shut (v:Word) (d i:Nat) : Bool := if i=d then false else v i

theorem Fits.silence (h:Fits x P v) (p:P (x+d)) :
    Fits x (cut 29 8 P (x+d)) (shut v d) := by
  constructor
  · intro z y f r b
    refine ⟨h.down z y f r b.1,?_⟩
    intro k;apply b.2;unfold D at *;omega
  · intro y a
    obtain ⟨f,u⟩:=h.keep y a.1
    refine ⟨f,?_⟩
    rcases u with l|⟨g,b⟩
    · exact .inl l
    have ne:y-x≠d := by
      intro e; exact a.2 (.inl (by unfold gap at g;omega))
    exact .inr ⟨g,by rw [shut,ite_eq_right ne];exact b⟩
  · intro y f u z
    have ne:x+d≠y := by
      subst_vars
      intro e; subst y
      simp [opt,shut] at u; omega
    by_cases t:P y
    · have dd:D 29 8 (x+d) y := Classical.byContradiction (fun n=>z ⟨t,n⟩)
      exact ⟨x+d,by unfold D at dd;omega,(h.keep _ p).1,fun b=>b.2 (.inl rfl),dd⟩
    have a:opt x v y := by
      rcases u with l|⟨g,b⟩
      · exact .inl l
      unfold shut at b
      split at b
      · contradiction
      · exact .inr ⟨g,b⟩
    obtain ⟨j,l,g,w,k⟩:=h.gone y f a t
    exact ⟨j,l,g,fun b=>w b.1,k⟩

def mask (x d h:Nat) (Q:Board) :=
  ∀ e, 51≤e → e≤57 → d≤e →
   (h.testBit (e-51)=true ↔ ∀ z,z<x+d → free z → D 29 8 z (x+e) → Q z)

def agrees (x d:Nat) (Q P:Board) := ∀ z,z<x+d → (P z ↔ Q z)

theorem Fits.enabled {Q:Board} {b:Nat} (h:Fits x P v) (same:agrees x d Q P)
    (m:mask x d b Q) (g:gap d) :
    P (x+d) ↔ active x d b ∧ v d=true := by
  constructor
  · intro p
    obtain ⟨_,bit,f⟩:=h.right p
    refine ⟨⟨f,?_⟩,bit⟩
    by_cases t:d<51
    · exact .inl t
    right
    apply (m d (by omega) (by unfold gap at g;omega) (Nat.le_refl _)).2
    intro z l zz dz
    exact (same z l).1 (h.down z _ zz dz p)
  · rintro ⟨⟨f,t⟩,bit⟩
    apply Classical.byContradiction; intro np
    obtain ⟨z,l,a,bz,dd⟩:=h.gone _ f (.inr (by simpa using And.intro g bit)) np
    by_cases u:z<x
    · exact bz (h.low u a)
    have high:51≤d := by unfold gap at g; unfold D at dd; omega
    exact bz ((same z l).2 ((m d high (by unfold gap at g;omega) (Nat.le_refl _)).1
      (t.resolve_left (by omega)) z l a dd))

end Eight29
