import CrestPassLakeGlyph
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
namespace Lake
variable {h n t j : Nat}


variable {f : Nat → Joint}

macro "lakePush " a:ident z:term:max p:ident q:ident : tactic =>
  `(tactic|
    (refine push (z:=$z) (p:=$p) (q:=$q) (by decide +kernel) (by omega)
      (($a _ (by omega) (by omega)).out (by simp [$p:ident] <;> omega))
      (($a _ (by omega) (by omega)).out (by simp [$q:ident] <;> omega)) ?_))

macro "lakeClose " a:ident p:ident q:ident y:ident g:ident : tactic =>
  `(tactic|
    (refine close (p:=$p) (q:=$q) (y:=$y) (g:=$g) (by decide +kernel)
      (($a _ (by omega) (by omega)).out (by simp [$p:ident] <;> omega))
      (($a _ (by omega) (by omega)).out (by simp [$q:ident] <;> omega))
      (($a _ (by omega) (by omega)).out (by simp [$y:ident] <;> omega))
      (($a _ (by omega) (by omega)).out (by simp [$g:ident] <;> omega))))

theorem bottom_hgap (l : 4≤n) (e : n%2=0) (lo : 1≤t) (hi : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠3) True (j≠t) True) :
    Good f .hgap n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      have v : t=4 ∨ t=3 ∨ t=2 ∨ t=1 := by omega
      rcases v with rfl|rfl|rfl|rfl
      · lakeClose a Profile.first behindH solid behindH
      · lakeClose a solid Profile.pair solid behindH
      · lakeClose a solid behindH Profile.first behindH
      · lakeClose a solid behindH solid Profile.pair
    by_cases v : t≤n-2
    · lakePush a .hgap solid solid
      exact ih _ (by omega) (by omega) (by omega) v (fun j l u=>a _ l (by omega))
    have fin : Good f .flat (n-2) := by
      refine bottom_flat (by omega) (by omega) ?_
      intro j l h
      have d:=a _ l (by omega)
      simpa [show j≠t by omega] using d
    by_cases i : t=n
    · lakePush a .flat Profile.first solid
      exact fin
    lakePush a .flat solid Profile.first
    exact fin

theorem bottom_pafter (l : 4≤n) (e : n%2=0) (lo : 2≤t ∧ t≠3) (hi : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠3 ∧ j≠t) True True True) :
    Good f .pafter n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      have v : t=4 ∨ t=2 := by omega
      rcases v with rfl|rfl
      · lakeClose a behindH behindH solid behindH
      · lakeClose a solid behindH behindH behindH
    by_cases v : t≤n-2
    · lakePush a .pafter solid solid
      exact ih _ (by omega) (by omega) (by omega) v (fun j l u=>a _ l (by omega))
    have fin : Good f .flat (n-2) := by
      refine bottom_flat (by omega) (by omega) ?_
      intro j l h
      have d:=a _ l (by omega)
      simpa [show j≠t by omega] using d
    by_cases i : t=n
    · lakePush a .flat behindH solid
      exact fin
    lakePush a .flat solid behindH
    exact fin

theorem bottom_dp (l : 4≤n) (e : n%2=0) (lo : 2≤t ∧ t≠3) (hi : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠3 ∧ j≠t) True False True) :
    Good f .dp n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      have v : t=4 ∨ t=2 := by omega
      rcases v with rfl|rfl
      · lakeClose a Profile.pair Profile.pair Profile.first Profile.pair
      · lakeClose a Profile.first Profile.pair Profile.pair Profile.pair
    by_cases v : t≤n-2
    · lakePush a .dp Profile.first Profile.first
      exact ih _ (by omega) (by omega) (by omega) v (fun j l u=>a _ l (by omega))
    have fin : Good f .dend (n-2) := by
      refine bottom_dend (by omega) (by omega) ?_
      intro j l h
      have d:=a _ l (by omega)
      simpa [show j≠t by omega] using d
    by_cases i : t=n
    · lakePush a .dend Profile.pair Profile.first
      exact fin
    lakePush a .dend Profile.first Profile.pair
    exact fin

theorem bottom_ng (l : 4≤n) (e : n%2=0) (lo : 2≤t) (hi : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠3) True False (j≠t)) :
    Good f .ng n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n
      have v : t=4 ∨ t=3 ∨ t=2 := by omega
      rcases v with rfl|rfl|rfl
      · lakeClose a blank Profile.pair Profile.first Profile.pair
      · lakeClose a Profile.first lastN Profile.first Profile.pair
      · lakeClose a Profile.first Profile.pair blank Profile.pair
    by_cases v : t≤n-2
    · lakePush a .ng Profile.first Profile.first
      exact ih _ (by omega) (by omega) (by omega) v (fun j l u=>a _ l (by omega))
    have fin : Good f .nend (n-2) := by
      refine bottom_nend (by omega) (by omega) ?_
      intro j l h
      have d:=a _ l (by omega)
      simpa [show j≠t by omega] using d
    by_cases i : t=n
    · lakePush a .nend blank Profile.first
      exact fin
    lakePush a .nend Profile.first blank
    exact fin

end Lake

end
end Screen.DuoPass.FifthHigh
