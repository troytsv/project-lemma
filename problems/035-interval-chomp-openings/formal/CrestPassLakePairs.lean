import CrestPassLakeBottom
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




macro "lakeChain " a:ident z:term:max p:ident q:ident : tactic =>
  `(tactic|
    (refine push (z:=$z) (p:=$p) (q:=$q) (by decide +kernel) (by omega)
      (($a _ (by omega) (by omega)).out (by simp [$p:ident, *] <;> omega))
      (($a _ (by omega) (by omega)).out (by simp [$q:ident, *] <;> omega)) ?_))


variable {f : Nat → Joint} {w z : Tag} {p : Joint} {L : Board}
theorem Good.pad (e : (w,p,p) ∈ arrows w) (l : 4≤r) (b : r≤n) (v : r%2=n%2)
    (a : ∀ j, r<j → j≤n → f j=p) (d : Good f w r) : Good f w n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases u : n=r
    · rwa [u]
    exact push e (by omega) (a _ (by omega) (by omega)) (a _ (by omega) (by omega))
      (ih _ (by omega) (by omega) (by omega) (fun j l u=>a _ l (by omega)))

theorem Good.change (d : Good f w n) (s : ∀ q ∈ arrows w, q ∈ arrows z)
    (t : ∀ q ∈ final w, q ∈ final z) : Good f z n := by
  cases d with
  | tail a => exact .tail (t _ a)
  | grow l a e => exact .grow l (s _ a) e

structure Ripple (L : Board) (h n : Nat) : Prop where
  lo : 6≤h
  hi : h≤n
  ev : h%2=0
  en : n%2=0
  miss : ¬L h
  full : ∀ j, 1≤j → j<h → L j
  agree : ∀ j, h<j → j≤n → j%2=0 → (L j ↔ L (j-1))

theorem Ripple.pop (d : Ripple L h n) (w : h<n) : Ripple L h (n-2) :=
  ⟨d.lo,by have :=d.en;have :=d.ev;omega,d.ev,by have :=d.en;omega,
    d.miss,d.full,fun j l u=>d.agree _ l (by omega)⟩

theorem plain (d : Ripple L h n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠3) True (L j) True) :
    Good f .pairs n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=d.lo;have :=d.hi;have :=d.ev;have :=d.en
    by_cases b : h=n
    · subst n
      have :=d.miss;have :=d.full (h-1) (by omega) (by omega)
      lakeChain a .flat Profile.first solid
      refine bottom_flat (by omega) (by omega) ?_
      intro j l u;simpa [d.full _ l (by omega)] using a _ l (by omega)
    have v:=d.agree n (by omega) (by omega) d.en
    have r:=ih _ (by omega) (d.pop (by omega)) (fun j l u=>a _ l (by omega))
    by_cases p : L n
    · have :=v.mp p;lakeChain a .pairs solid solid;exact r
    have :=mt v.mpr p;lakeChain a .pairs Profile.first Profile.first;exact r

theorem side (d : Ripple L h n) (lo : 1≤t) (hi : t<h)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (j≠1 ∧ j≠3) True (L j ∧ j≠t) True) :
    Good f .sidepair n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=d.lo;have :=d.hi;have :=d.ev;have :=d.en
    by_cases b : h=n
    · subst n
      have :=d.miss;have :=d.full (h-1) (by omega) (by omega)
      by_cases t' : t=h-1
      · lakeChain a .flat Profile.first Profile.first
        refine bottom_flat (by omega) (by omega) ?_
        intro j l u;simpa [d.full _ l (by omega),show j≠t by omega] using a _ l (by omega)
      lakeChain a .hgap Profile.first solid
      refine bottom_hgap (by omega) (by omega) lo (by omega) ?_
      intro j l u;simpa [d.full _ l (by omega)] using a _ l (by omega)
    have v:=d.agree n (by omega) (by omega) d.en
    have r:=ih _ (by omega) (d.pop (by omega)) (fun j l u=>a _ l (by omega))
    by_cases p : L n
    · have :=v.mp p;lakeChain a .sidepair solid solid;exact r
    have :=mt v.mpr p;lakeChain a .sidepair Profile.first Profile.first;exact r

end Lake

end
end Screen.DuoPass.FifthHigh
