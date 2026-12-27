import CrestPassShadeTail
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


variable {f : Nat → Joint} {Q : Board} (d : Run Q b)
include d
theorem bottom_flat (l : b+2≤n) (e : n%2=0)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j) True True True) :
    Good f .flat n := by
  have :=d.lo;have :=d.ev
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=(d.hi (b+2) (by omega)).mpr (by omega)
    have :=(d.hi b (by omega)).mpr (by omega)
    have : ¬Q (b+1) := fun q=>(d.hi _ (by omega)).mp q rfl
    by_cases v : n=b+2
    · subst n
      have eqn : b+2-1=b+1 := by omega
      shadePush a .f1 solid behindH
      exact (last_f d.lo d.ev d.tw d.one (fun j l u=>a j l (by omega))).1 ((d.hi _ (by omega)).mpr (by omega))
    have :=(d.hi n (by omega)).mpr (by omega)
    have :=(d.hi (n-1) (by omega)).mpr (by omega)
    shadePush a .flat solid solid
    exact ih _ (by omega) (by omega) (by omega) (fun j l u=>a _ l (by omega))

theorem bottom_dend (l : b+2≤n) (e : n%2=0)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j) True False True) :
    Good f .dend n := by
  have :=d.lo;have :=d.ev
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=(d.hi (b+2) (by omega)).mpr (by omega)
    have :=(d.hi b (by omega)).mpr (by omega)
    have : ¬Q (b+1) := fun q=>(d.hi _ (by omega)).mp q rfl
    by_cases v : n=b+2
    · subst n
      have eqn : b+2-1=b+1 := by omega
      shadePush a .d1 Profile.first Profile.pair
      exact (last_d d.lo d.ev d.tw d.one (fun j l u=>a j l (by omega))).1 ((d.hi _ (by omega)).mpr (by omega))
    have :=(d.hi n (by omega)).mpr (by omega)
    have :=(d.hi (n-1) (by omega)).mpr (by omega)
    shadePush a .dend Profile.first Profile.first
    exact ih _ (by omega) (by omega) (by omega) (fun j l u=>a _ l (by omega))

theorem bottom_nend (l : b+2≤n) (e : n%2=0)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j) True False True) :
    Good f .nend n := by
  have :=d.lo;have :=d.ev
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=(d.hi (b+2) (by omega)).mpr (by omega)
    have :=(d.hi b (by omega)).mpr (by omega)
    have : ¬Q (b+1) := fun q=>(d.hi _ (by omega)).mp q rfl
    by_cases v : n=b+2
    · subst n
      have eqn : b+2-1=b+1 := by omega
      shadePush a .d1 Profile.first Profile.pair
      exact (last_d d.lo d.ev d.tw d.one (fun j l u=>a j l (by omega))).1 ((d.hi _ (by omega)).mpr (by omega))
    have :=(d.hi n (by omega)).mpr (by omega)
    have :=(d.hi (n-1) (by omega)).mpr (by omega)
    shadePush a .nend Profile.first Profile.first
    exact ih _ (by omega) (by omega) (by omega) (fun j l u=>a _ l (by omega))

theorem bottom_hgap (l : b+2≤n) (e : n%2=0) (lo : 1≤t) (hi : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j) True (j≠t) True) :
    Good f .hgap n := by
  have :=d.lo;have :=d.ev
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=(d.hi (b+2) (by omega)).mpr (by omega)
    have :=(d.hi b (by omega)).mpr (by omega)
    have : ¬Q (b+1) := fun q=>(d.hi _ (by omega)).mp q rfl
    by_cases v : n=b+2
    · subst n
      have eqn : b+2-1=b+1 := by omega
      by_cases u : t≤b
      · shadePush a .h1 solid behindH
        exact (last_h d.lo d.ev d.tw d.one lo u (fun j l v=>a j l (by omega))).1 ((d.hi _ (by omega)).mpr (by omega))
      have q:= (last_f (f:=f) d.lo d.ev d.tw d.one (by
        intro j l u;simpa [show j≠t by omega] using a j l (by omega))).1 ((d.hi _ (by omega)).mpr (by omega))
      by_cases c : t=b+2
      · shadePush a .f1 Profile.first behindH;exact q
      shadePush a .f1 solid Profile.pair;exact q
    have :=(d.hi n (by omega)).mpr (by omega)
    have :=(d.hi (n-1) (by omega)).mpr (by omega)
    by_cases u : t≤n-2
    · shadePush a .hgap solid solid
      exact ih _ (by omega) (by omega) (by omega) u (fun j l u=>a _ l (by omega))
    have fin : Good f .flat (n-2) := by
      refine bottom_flat d (by omega) (by omega) ?_
      intro j l h;simpa [show j≠t by omega] using a _ l (by omega)
    by_cases v : t=n
    · shadePush a .flat Profile.first solid;exact fin
    shadePush a .flat solid Profile.first;exact fin

theorem bottom_ng (l : b+2≤n) (e : n%2=0) (lo : 2≤t) (hi : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j) True False (j≠t)) :
    Good f .ng n := by
  have :=d.lo;have :=d.ev
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=(d.hi (b+2) (by omega)).mpr (by omega)
    have :=(d.hi b (by omega)).mpr (by omega)
    have : ¬Q (b+1) := fun q=>(d.hi _ (by omega)).mp q rfl
    by_cases v : n=b+2
    · subst n
      have eqn : b+2-1=b+1 := by omega
      by_cases u : t≤b
      · shadePush a .g1 Profile.first Profile.pair
        exact (last_g d.lo d.ev d.tw d.one lo u (fun j l v=>a j l (by omega))).1 ((d.hi _ (by omega)).mpr (by omega))
      have q:= (last_d (f:=f) d.lo d.ev d.tw d.one (by
        intro j l u;simpa [show j≠t by omega] using a j l (by omega))).1 ((d.hi _ (by omega)).mpr (by omega))
      by_cases c : t=b+2
      · shadePush a .d1 Lake.blank Profile.pair;exact q
      shadePush a .d1 Profile.first lastN;exact q
    have :=(d.hi n (by omega)).mpr (by omega)
    have :=(d.hi (n-1) (by omega)).mpr (by omega)
    by_cases u : t≤n-2
    · shadePush a .ng Profile.first Profile.first
      exact ih _ (by omega) (by omega) (by omega) u (fun j l u=>a _ l (by omega))
    have fin : Good f .nend (n-2) := by
      refine bottom_nend d (by omega) (by omega) ?_
      intro j l h;simpa [show j≠t by omega] using a _ l (by omega)
    by_cases v : t=n
    · shadePush a .nend Lake.blank Profile.first;exact fin
    shadePush a .nend Profile.first Lake.blank;exact fin

theorem bottom_dp (l : b+2≤n) (e : n%2=0) (lo : b≤t ∧ t≠b+1) (hi : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j ∧ j≠t) True False True) :
    Good f .dp n := by
  have :=d.lo;have :=d.ev
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=(d.hi (b+2) (by omega)).mpr (by omega)
    have :=(d.hi b (by omega)).mpr (by omega)
    have : ¬Q (b+1) := fun q=>(d.hi _ (by omega)).mp q rfl
    by_cases v : n=b+2
    · subst n
      have eqn : b+2-1=b+1 := by omega
      by_cases c : t=b
      · shadePush a .d0 Profile.first Profile.pair
        refine (last_d (Q:=fun j=>Q j ∧ j≠t) d.lo d.ev ?_ (fun h=>d.one h.1)
          (fun j l u=>a j l (by omega))).2 (by simp [c])
        intro j l v e;exact and_congr (d.tw _ l v e) (by omega)
      shadePush a .d1 Profile.pair Profile.pair
      exact (last_d (f:=f) d.lo d.ev d.tw d.one (by
        intro j l u;simpa [show j≠t by omega] using a j l (by omega))).1 ((d.hi _ (by omega)).mpr (by omega))
    have :=(d.hi n (by omega)).mpr (by omega)
    have :=(d.hi (n-1) (by omega)).mpr (by omega)
    by_cases u : t≤n-2
    · shadePush a .dp Profile.first Profile.first
      exact ih _ (by omega) (by omega) (by omega) u (fun j l u=>a _ l (by omega))
    have fin : Good f .dend (n-2) := by
      refine bottom_dend d (by omega) (by omega) ?_
      intro j l h;simpa [show j≠t by omega] using a _ l (by omega)
    by_cases v : t=n
    · shadePush a .dend Profile.pair Profile.first;exact fin
    shadePush a .dend Profile.first Profile.pair;exact fin

theorem bottom_pafter (l : b+2≤n) (e : n%2=0) (lo : b≤t ∧ t≠b+1) (hi : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j ∧ j≠t) True True True) :
    Good f .pafter n := by
  have :=d.lo;have :=d.ev
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=(d.hi (b+2) (by omega)).mpr (by omega)
    have :=(d.hi b (by omega)).mpr (by omega)
    have : ¬Q (b+1) := fun q=>(d.hi _ (by omega)).mp q rfl
    by_cases v : n=b+2
    · subst n
      have eqn : b+2-1=b+1 := by omega
      by_cases c : t=b
      · shadePush a .f0 solid behindH
        refine (last_f (Q:=fun j=>Q j ∧ j≠t) d.lo d.ev ?_ (fun h=>d.one h.1)
          (fun j l u=>a j l (by omega))).2 (by simp [c])
        intro j l v e;exact and_congr (d.tw _ l v e) (by omega)
      shadePush a .f1 behindH behindH
      exact (last_f (f:=f) d.lo d.ev d.tw d.one (by
        intro j l u;simpa [show j≠t by omega] using a j l (by omega))).1 ((d.hi _ (by omega)).mpr (by omega))
    have :=(d.hi n (by omega)).mpr (by omega)
    have :=(d.hi (n-1) (by omega)).mpr (by omega)
    by_cases u : t≤n-2
    · shadePush a .pafter solid solid
      exact ih _ (by omega) (by omega) (by omega) u (fun j l u=>a _ l (by omega))
    have fin : Good f .flat (n-2) := by
      refine bottom_flat d (by omega) (by omega) ?_
      intro j l h;simpa [show j≠t by omega] using a _ l (by omega)
    by_cases v : t=n
    · shadePush a .flat behindH solid;exact fin
    shadePush a .flat solid behindH;exact fin


end Shade
end
end Screen.DuoPass.FifthHigh

