import CrestPassFourBottom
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


variable {f : Nat → Joint} {L : Board}
theorem plain (d : Ripple L h n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4) True (L j) True) :
    Good f .pairs n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=d.lo;have :=d.hi;have :=d.ev;have :=d.en
    by_cases b : h=n
    · subst n
      have :=d.miss;have :=d.full (h-1) (by omega) (by omega)
      quadPush a .flat Profile.first solid
      refine bottom_flat (by omega) (by omega) ?_
      intro j l u;simpa [d.full _ l (by omega)] using a _ l (by omega)
    have v:=d.agree n (by omega) (by omega) d.en
    have r:=ih _ (by omega) (d.pop (by omega)) (fun j l u=>a _ l (by omega))
    by_cases p : L n
    · have :=v.mp p;quadPush a .pairs solid solid;exact r
    have :=mt v.mpr p;quadPush a .pairs Profile.first Profile.first;exact r

theorem side (d : Ripple L h n) (lo : 1≤t) (hi : t<h)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4) True (L j ∧ j≠t) True) :
    Good f .sidepair n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=d.lo;have :=d.hi;have :=d.ev;have :=d.en
    by_cases b : h=n
    · subst n
      have :=d.miss;have :=d.full (h-1) (by omega) (by omega)
      by_cases t' : t=h-1
      · quadPush a .flat Profile.first Profile.first
        refine bottom_flat (by omega) (by omega) ?_
        intro j l u;simpa [d.full _ l (by omega),show j≠t by omega] using a _ l (by omega)
      quadPush a .hgap Profile.first solid
      refine bottom_hgap (by omega) (by omega) lo (by omega) ?_
      intro j l u;simpa [d.full _ l (by omega)] using a _ l (by omega)
    have v:=d.agree n (by omega) (by omega) d.en
    have r:=ih _ (by omega) (d.pop (by omega)) (fun j l u=>a _ l (by omega))
    by_cases p : L n
    · have :=v.mp p;quadPush a .sidepair solid solid;exact r
    have :=mt v.mpr p;quadPush a .sidepair Profile.first Profile.first;exact r

theorem lower (d : Ripple L h n) (lo : 2≤t ∧ t≠4) (hi : t≤h-2)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4 ∧ j≠t) True (L j) True) :
    Good f .pg n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=d.lo;have :=d.hi;have :=d.ev;have :=d.en
    by_cases b : h=n
    · subst n
      have :=d.miss;have :=d.full (h-1) (by omega) (by omega)
      by_cases u : t≤h-2
      · quadPush a .pafter Profile.first solid
        refine bottom_pafter (by omega) (by omega) lo u ?_
        intro j l w;simpa [d.full _ l (by omega)] using a _ l (by omega)
      omega
    have v:=d.agree n (by omega) (by omega) d.en
    by_cases u : t≤n-2
    · have q:=ih _ (by omega) (d.pop (by omega)) (fun j l u=>a _ l (by omega))
      by_cases p : L n
      · have :=v.mp p;quadPush a .pg solid solid;exact q
      have :=mt v.mpr p;quadPush a .pg Profile.first Profile.first;exact q
    omega

theorem shortUpper (d : Ripple L h n) (lo : 2≤t ∧ t≠4) (hi : t≤h-2) (o : ¬L n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4 ∧ j≠t) True (L j) True) :
    Good f .pp n := by
  have :=d.lo;have :=d.hi;have :=d.ev;have :=d.en
  by_cases b : h=n
  · subst n
    have :=d.full (h-1) (by omega) (by omega)
    quadPush a .pafter Profile.first solid
    refine bottom_pafter (by omega) (by omega) lo hi ?_
    intro j l w;simpa [d.full _ l (by omega)] using a _ l (by omega)
  have :=mt (d.agree _ (by omega) (by omega) d.en).mpr o
  quadPush a .pg Profile.first Profile.first
  exact lower (d.pop (by omega)) lo hi (fun j l u=>a _ l (by omega))

theorem diagonal (l : 6≤n) (e : n%2=0) (lo : 3≤t ∧ t≠4) (hi : t≤n-2)
    (a : ∀ j, 1≤j → j≤n →
      Glyph (f j) (j≠1 ∧ j≠4 ∧ j≠t ∧ j<n-1) (j≠n-1) (j=n) True) :
    Good f .d9 n := by
  quadPush a .dp behindH dropD
  refine bottom_dp (by omega) (by omega) lo hi ?_
  intro j l u;simpa [show j<n-1 by omega,show j≠n-1 by omega,show j≠n by omega] using a _ l (by omega)

theorem wall (l : 6≤n) (e : n%2=0) (lo : 2≤t) (hi : t<n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4) True False (j≠t)) :
    Good f .dk n := by
  by_cases b : t=n-1
  · quadPush a .nend Profile.first Lake.blank
    refine bottom_nend (by omega) (by omega) ?_
    intro j l u;simpa [show j≠t by omega] using a _ l (by omega)
  quadPush a .ng Profile.first Profile.first
  exact bottom_ng (by omega) (by omega) lo (by omega) (fun j l u=>a _ l (by omega))

#print axioms shortUpper
#print axioms diagonal
#print axioms wall


theorem bottom_second (l : 4≤n) (e : n%2=0)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4 ∧ j≠2) True True True) :
    Good f .hgap n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n=4
    · subst n;quadEnd a behindH solid behindH behindH
    quadPush a .hgap solid solid
    exact ih _ (by omega) (by omega) (by omega) (fun j l u=>a _ l (by omega))

theorem second (d : Ripple L h n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠4 ∧ j≠2) True (L j) True) :
    Good f .sidepair n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=d.lo;have :=d.hi;have :=d.ev;have :=d.en
    by_cases b : h=n
    · subst n
      have :=d.miss;have :=d.full (h-1) (by omega) (by omega)
      quadPush a .hgap Profile.first solid
      refine bottom_second (by omega) (by omega) ?_
      intro j l u;simpa [d.full _ l (by omega)] using a _ l (by omega)
    have v:=d.agree n (by omega) (by omega) d.en
    have r:=ih _ (by omega) (d.pop (by omega)) (fun j l u=>a _ l (by omega))
    by_cases p : L n
    · have :=v.mp p;quadPush a .sidepair solid solid;exact r
    have :=mt v.mpr p;quadPush a .sidepair Profile.first Profile.first;exact r

end Quad
end
end Screen.DuoPass.FifthHigh

