import CrestPassShade
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
set_option maxRecDepth 5000
namespace Shade
open Lake (Context blank takeOne takeTwo stepAt Glyph Ripple Line rightLine sideLine darkLine glyph)
variable {h n t j : Nat}


variable {f : Nat → Joint} {Q : Board}

def Twins (Q : Board) (n : Nat) := ∀ j, 2≤j → j<n → j%2=0 → (Q j ↔ Q (j+1))

structure Run (Q : Board) (i : Nat) : Prop where
  lo : 4≤i
  ev : i%2=0
  zero : Q 0
  one : ¬Q 1
  tw : Twins Q i
  hi : ∀ j, i≤j → (Q j ↔ j≠i+1)

theorem Twins.next (u : Twins Q n) (e : n%2=0) (l : 4≤n) :
    (Q (n-2) ↔ Q (n-1)) := by
  rw [u _ (by omega) (by omega) (by omega),show n-2+1=n-1 by omega]

theorem Twins.drop (u : Twins Q n) : Twins Q (n-2) :=
  fun j l v=>u j l (by omega)

macro "shadePush " a:ident z:term:max p:ident q:ident : tactic =>
  `(tactic|
    (refine push (z:=$z) (p:=$p) (q:=$q) (by decide +kernel) (by omega)
      (($a _ (by omega) (by omega)).out (by simp [$p:ident, *] <;> omega))
      (($a _ (by omega) (by omega)).out (by simp [$q:ident, *] <;> omega)) ?_))

macro "shadeEnd " a:ident p:ident q:ident y:ident g:ident : tactic =>
  `(tactic|
    (refine close (p:=$p) (q:=$q) (y:=$y) (g:=$g) (by decide +kernel)
      (($a _ (by omega) (by omega)).out (by simp [$p:ident, *] <;> omega))
      (($a _ (by omega) (by omega)).out (by simp [$q:ident, *] <;> omega))
      (($a _ (by omega) (by omega)).out (by simp [$y:ident, *] <;> omega))
      (($a _ (by omega) (by omega)).out (by simp [$g:ident, *] <;> omega))))

theorem last_f (l : 4≤n) (e : n%2=0) (u : Twins Q n) (one : ¬Q 1) 
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j) True True True) :
    (Q n → Good f .f1 n) ∧ (¬Q n → Good f .f0 n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b₀ : n=4
    · subst n
      have m : Q 2 ↔ Q 3 := u 2 (by omega) (by omega) (by omega)
      constructor <;> intro r <;> by_cases v : Q 2
      · have := m.mp v
        shadeEnd a solid solid solid behindH
      · have := mt m.mpr v
        shadeEnd a solid behindH behindH behindH
      · have := m.mp v
        shadeEnd a behindH solid solid behindH
      · have := mt m.mpr v
        shadeEnd a behindH behindH behindH behindH
    have m:=u.next e l
    have d:=ih _ (by omega) (by omega) (by omega) u.drop (fun j l u=>a _ l (by omega))
    constructor <;> intro r <;> by_cases v : Q (n-2)
    · have := m.mp v
      shadePush a .f1 solid solid;exact d.1 v
    · have := mt m.mpr v
      shadePush a .f0 solid behindH;exact d.2 v
    · have := m.mp v
      shadePush a .f1 behindH solid;exact d.1 v
    · have := mt m.mpr v
      shadePush a .f0 behindH behindH;exact d.2 v

theorem last_d (l : 4≤n) (e : n%2=0) (u : Twins Q n) (one : ¬Q 1) 
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j) True False True) :
    (Q n → Good f .d1 n) ∧ (¬Q n → Good f .d0 n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b₀ : n=4
    · subst n
      have m : Q 2 ↔ Q 3 := u 2 (by omega) (by omega) (by omega)
      constructor <;> intro r <;> by_cases v : Q 2
      · have := m.mp v
        shadeEnd a Profile.first Profile.first Profile.first Profile.pair
      · have := mt m.mpr v
        shadeEnd a Profile.first Profile.pair Profile.pair Profile.pair
      · have := m.mp v
        shadeEnd a Profile.pair Profile.first Profile.first Profile.pair
      · have := mt m.mpr v
        shadeEnd a Profile.pair Profile.pair Profile.pair Profile.pair
    have m:=u.next e l
    have d:=ih _ (by omega) (by omega) (by omega) u.drop (fun j l u=>a _ l (by omega))
    constructor <;> intro r <;> by_cases v : Q (n-2)
    · have := m.mp v
      shadePush a .d1 Profile.first Profile.first;exact d.1 v
    · have := mt m.mpr v
      shadePush a .d0 Profile.first Profile.pair;exact d.2 v
    · have := m.mp v
      shadePush a .d1 Profile.pair Profile.first;exact d.1 v
    · have := mt m.mpr v
      shadePush a .d0 Profile.pair Profile.pair;exact d.2 v

theorem last_h (l : 4≤n) (e : n%2=0) (u : Twins Q n) (one : ¬Q 1) (b : 1≤t) (z : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j) True (j≠t) True) :
    (Q n → Good f .h1 n) ∧ (¬Q n → Good f .h0 n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b₀ : n=4
    · subst n
      have m : Q 2 ↔ Q 3 := u 2 (by omega) (by omega) (by omega)
      constructor <;> intro r <;> by_cases v : Q 2
      · have := m.mp v
        have d : t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
        rcases d with rfl|rfl|rfl|rfl
        · shadeEnd a solid solid solid Profile.pair
        · shadeEnd a solid solid Profile.first behindH
        · shadeEnd a solid Profile.first solid behindH
        · shadeEnd a Profile.first solid solid behindH
      · have := mt m.mpr v
        have d : t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
        rcases d with rfl|rfl|rfl|rfl
        · shadeEnd a solid behindH behindH Profile.pair
        · shadeEnd a solid behindH Profile.pair behindH
        · shadeEnd a solid Profile.pair behindH behindH
        · shadeEnd a Profile.first behindH behindH behindH
      · have := m.mp v
        have d : t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
        rcases d with rfl|rfl|rfl|rfl
        · shadeEnd a behindH solid solid Profile.pair
        · shadeEnd a behindH solid Profile.first behindH
        · shadeEnd a behindH Profile.first solid behindH
        · shadeEnd a Profile.pair solid solid behindH
      · have := mt m.mpr v
        have d : t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
        rcases d with rfl|rfl|rfl|rfl
        · shadeEnd a behindH behindH behindH Profile.pair
        · shadeEnd a behindH behindH Profile.pair behindH
        · shadeEnd a behindH Profile.pair behindH behindH
        · shadeEnd a Profile.pair behindH behindH behindH
    have m:=u.next e l
    by_cases t₀ : t≤n-2
    · have d:=ih _ (by omega) (by omega) (by omega) u.drop t₀ (fun j l u=>a _ l (by omega))
      constructor <;> intro r <;> by_cases v : Q (n-2)
      · have := m.mp v
        shadePush a .h1 solid solid;exact d.1 v
      · have := mt m.mpr v
        shadePush a .h0 solid behindH;exact d.2 v
      · have := m.mp v
        shadePush a .h1 behindH solid;exact d.1 v
      · have := mt m.mpr v
        shadePush a .h0 behindH behindH;exact d.2 v
    have d:=last_f (f:=f) (by omega : 4≤n-2) (by omega) u.drop one (by
      intro j l u;simpa [show j≠t by omega] using a j l (by omega))
    constructor <;> intro r <;> by_cases v : Q (n-2)
    · have := m.mp v
      by_cases t₁ : t=n
      · shadePush a .f1 Profile.first solid;exact d.1 v
      shadePush a .f1 solid Profile.first;exact d.1 v
    · have := mt m.mpr v
      by_cases t₁ : t=n
      · shadePush a .f0 Profile.first behindH;exact d.2 v
      shadePush a .f0 solid Profile.pair;exact d.2 v
    · have := m.mp v
      by_cases t₁ : t=n
      · shadePush a .f1 Profile.pair solid;exact d.1 v
      shadePush a .f1 behindH Profile.first;exact d.1 v
    · have := mt m.mpr v
      by_cases t₁ : t=n
      · shadePush a .f0 Profile.pair behindH;exact d.2 v
      shadePush a .f0 behindH Profile.pair;exact d.2 v

theorem last_g (l : 4≤n) (e : n%2=0) (u : Twins Q n) (one : ¬Q 1) (b : 2≤t) (z : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j) True False (j≠t)) :
    (Q n → Good f .g1 n) ∧ (¬Q n → Good f .g0 n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b₀ : n=4
    · subst n
      have m : Q 2 ↔ Q 3 := u 2 (by omega) (by omega) (by omega)
      constructor <;> intro r <;> by_cases v : Q 2
      · have := m.mp v
        have d : t=2 ∨ t=3 ∨ t=4 := by omega
        rcases d with rfl|rfl|rfl
        · shadeEnd a Profile.first Profile.first Lake.blank Profile.pair
        · shadeEnd a Profile.first Lake.blank Profile.first Profile.pair
        · shadeEnd a Lake.blank Profile.first Profile.first Profile.pair
      · have := mt m.mpr v
        have d : t=2 ∨ t=3 ∨ t=4 := by omega
        rcases d with rfl|rfl|rfl
        · shadeEnd a Profile.first Profile.pair lastN Profile.pair
        · shadeEnd a Profile.first lastN Profile.pair Profile.pair
        · shadeEnd a Lake.blank Profile.pair Profile.pair Profile.pair
      · have := m.mp v
        have d : t=2 ∨ t=3 ∨ t=4 := by omega
        rcases d with rfl|rfl|rfl
        · shadeEnd a Profile.pair Profile.first Lake.blank Profile.pair
        · shadeEnd a Profile.pair Lake.blank Profile.first Profile.pair
        · shadeEnd a lastN Profile.first Profile.first Profile.pair
      · have := mt m.mpr v
        have d : t=2 ∨ t=3 ∨ t=4 := by omega
        rcases d with rfl|rfl|rfl
        · shadeEnd a Profile.pair Profile.pair lastN Profile.pair
        · shadeEnd a Profile.pair lastN Profile.pair Profile.pair
        · shadeEnd a lastN Profile.pair Profile.pair Profile.pair
    have m:=u.next e l
    by_cases t₀ : t≤n-2
    · have d:=ih _ (by omega) (by omega) (by omega) u.drop t₀ (fun j l u=>a _ l (by omega))
      constructor <;> intro r <;> by_cases v : Q (n-2)
      · have := m.mp v
        shadePush a .g1 Profile.first Profile.first;exact d.1 v
      · have := mt m.mpr v
        shadePush a .g0 Profile.first Profile.pair;exact d.2 v
      · have := m.mp v
        shadePush a .g1 Profile.pair Profile.first;exact d.1 v
      · have := mt m.mpr v
        shadePush a .g0 Profile.pair Profile.pair;exact d.2 v
    have d:=last_d (f:=f) (by omega : 4≤n-2) (by omega) u.drop one (by
      intro j l u;simpa [show j≠t by omega] using a j l (by omega))
    constructor <;> intro r <;> by_cases v : Q (n-2)
    · have := m.mp v
      by_cases t₁ : t=n
      · shadePush a .d1 Lake.blank Profile.first;exact d.1 v
      shadePush a .d1 Profile.first Lake.blank;exact d.1 v
    · have := mt m.mpr v
      by_cases t₁ : t=n
      · shadePush a .d0 Lake.blank Profile.pair;exact d.2 v
      shadePush a .d0 Profile.first lastN;exact d.2 v
    · have := m.mp v
      by_cases t₁ : t=n
      · shadePush a .d1 lastN Profile.first;exact d.1 v
      shadePush a .d1 Profile.pair Lake.blank;exact d.1 v
    · have := mt m.mpr v
      by_cases t₁ : t=n
      · shadePush a .d0 lastN Profile.pair;exact d.2 v
      shadePush a .d0 Profile.pair lastN;exact d.2 v


end Shade
end
end Screen.DuoPass.FifthHigh

