import CrestPassFour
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
namespace Quad
open Lake (Context blank takeOne takeTwo stepAt Glyph Ripple Line rightLine sideLine darkLine glyph)
variable {h n t j : Nat}


variable {f : Nat → Joint}
theorem bottom_flat (l : 4≤n) (e : n%2=0)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4) True True True) :
    Good f .flat n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      quadEnd a behindH solid solid behindH
    refine push (z:=.flat) (p:=solid) (q:=solid) (by decide +kernel) (by omega) ?_ ?_ ?_
    · exact (a _ (by omega) (by omega)).out (by simp [solid] <;> omega)
    · exact (a _ (by omega) (by omega)).out (by simp [solid] <;> omega)
    exact ih _ (by omega) (by omega) (by omega) (fun j l u=>a _ l (by omega))

theorem bottom_dend (l : 4≤n) (e : n%2=0)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4) True False True) :
    Good f .dend n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      quadEnd a Profile.pair Profile.first Profile.first Profile.pair
    refine push (z:=.dend) (p:=Profile.first) (q:=Profile.first) (by decide +kernel) (by omega) ?_ ?_ ?_
    · exact (a _ (by omega) (by omega)).out (by simp [Profile.first] <;> omega)
    · exact (a _ (by omega) (by omega)).out (by simp [Profile.first] <;> omega)
    exact ih _ (by omega) (by omega) (by omega) (fun j l u=>a _ l (by omega))

theorem bottom_nend (l : 4≤n) (e : n%2=0)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4) True False True) :
    Good f .nend n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      quadEnd a Profile.pair Profile.first Profile.first Profile.pair
    refine push (z:=.nend) (p:=Profile.first) (q:=Profile.first) (by decide +kernel) (by omega) ?_ ?_ ?_
    · exact (a _ (by omega) (by omega)).out (by simp [Profile.first] <;> omega)
    · exact (a _ (by omega) (by omega)).out (by simp [Profile.first] <;> omega)
    exact ih _ (by omega) (by omega) (by omega) (fun j l u=>a _ l (by omega))

theorem bottom_hgap (l : 4≤n) (e : n%2=0) (lo : 1≤t) (hi : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4) True (j≠t) True) :
    Good f .hgap n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      have v : t=4 ∨ t=3 ∨ t=2 ∨ t=1 := by omega
      rcases v with rfl|rfl|rfl|rfl
      · quadEnd a Profile.pair solid solid behindH
      · quadEnd a behindH Profile.first solid behindH
      · quadEnd a behindH solid Profile.first behindH
      · quadEnd a behindH solid solid Profile.pair
    by_cases v : t≤n-2
    · quadPush a .hgap solid solid
      exact ih _ (by omega) (by omega) (by omega) v (fun j l u=>a _ l (by omega))
    have fin : Good f .flat (n-2) := by
      refine bottom_flat (by omega) (by omega) ?_
      intro j l h
      have d:=a _ l (by omega)
      simpa [show j≠t by omega] using d
    by_cases i : t=n
    · quadPush a .flat Profile.first solid
      exact fin
    quadPush a .flat solid Profile.first
    exact fin

theorem bottom_pafter (l : 4≤n) (e : n%2=0) (lo : 2≤t ∧ t≠4) (hi : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4 ∧ j≠t) True True True) :
    Good f .pafter n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      have v : t=3 ∨ t=2 := by omega
      rcases v with rfl|rfl
      · quadEnd a behindH behindH solid behindH
      · quadEnd a behindH solid behindH behindH
    by_cases v : t≤n-2
    · quadPush a .pafter solid solid
      exact ih _ (by omega) (by omega) (by omega) v (fun j l u=>a _ l (by omega))
    have fin : Good f .flat (n-2) := by
      refine bottom_flat (by omega) (by omega) ?_
      intro j l h
      have d:=a _ l (by omega)
      simpa [show j≠t by omega] using d
    by_cases i : t=n
    · quadPush a .flat behindH solid
      exact fin
    quadPush a .flat solid behindH
    exact fin

theorem bottom_dp (l : 4≤n) (e : n%2=0) (lo : 3≤t ∧ t≠4) (hi : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4 ∧ j≠t) True False True) :
    Good f .dp n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      have : t=3:=by omega
      quadEnd a Profile.pair Profile.pair Profile.first Profile.pair
    by_cases v : t≤n-2
    · quadPush a .dp Profile.first Profile.first
      exact ih _ (by omega) (by omega) (by omega) v (fun j l u=>a _ l (by omega))
    have fin : Good f .dend (n-2) := by
      refine bottom_dend (by omega) (by omega) ?_
      intro j l h
      have d:=a _ l (by omega)
      simpa [show j≠t by omega] using d
    by_cases i : t=n
    · quadPush a .dend Profile.pair Profile.first
      exact fin
    quadPush a .dend Profile.first Profile.pair
    exact fin

theorem bottom_ng (l : 4≤n) (e : n%2=0) (lo : 2≤t) (hi : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4) True False (j≠t)) :
    Good f .ng n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      have v : t=4 ∨ t=3 ∨ t=2 := by omega
      rcases v with rfl|rfl|rfl
      · quadEnd a lastN Profile.first Profile.first Profile.pair
      · quadEnd a Profile.pair Lake.blank Profile.first Profile.pair
      · quadEnd a Profile.pair Profile.first Lake.blank Profile.pair
    by_cases v : t≤n-2
    · quadPush a .ng Profile.first Profile.first
      exact ih _ (by omega) (by omega) (by omega) v (fun j l u=>a _ l (by omega))
    have fin : Good f .nend (n-2) := by
      refine bottom_nend (by omega) (by omega) ?_
      intro j l h
      have d:=a _ l (by omega)
      simpa [show j≠t by omega] using d
    by_cases i : t=n
    · quadPush a .nend Lake.blank Profile.first
      exact fin
    quadPush a .nend Profile.first Lake.blank
    exact fin


end Quad
end
end Screen.DuoPass.FifthHigh

