import CrestPassShadeHigher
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

variable {Q : Board} (R : Run Q b)
theorem check (s : Bounds a c k m) {z : Nat} (f : Ready a c P)
    (cap : ∀ x, P x → x<4*a) (d0 : P (2*a)) (q0 : P (3*a)) (l : 6≤r)
    (u : r≤m) (e : r%2=0) (v : Line a k m z P)
    (start : Context.start z ∈ states w) (pad : (w,p,p) ∈ arrows w)
    (g : ∀ j, r<j → j≤m → joint a k P j=p) (b : Good (joint a k P) w r) :
    Loss a c off P := by
  have :=s.l;have :=s.w;have :=s.odd;have :=s.e
  obtain ⟨i,ik⟩:∃ i, m+(1+2*i)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨n,bn⟩:∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  refine (lowerBoard s.toSize (CrestWord.certify ik bn) f (fun x p=>Nat.le_of_lt (cap x p))).mp (calculate.mpr ?_)
  have t : Profile.tip a P=Profile.right := by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    exact ⟨d0,q0,fun p=>Nat.lt_irrefl _ (cap _ p)⟩
  rw [t,v i ik]
  refine firstTwo n z ?_ start
  rw [bn]
  exact Good.pad pad (by omega) u (by omega) g b

include R
theorem plain (d : Ripple L h n) (lb : b+4≤h)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j) True (L j) True) :
    Good f .pairs n := by
  have :=R.lo
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=R.lo;have :=d.lo;have :=d.hi;have :=d.ev;have :=d.en
    have :=(R.hi n (by omega)).mpr (by omega)
    have :=(R.hi (n-1) (by omega)).mpr (by omega)
    by_cases b : h=n
    · subst n
      have :=d.miss;have :=d.full (h-1) (by omega) (by omega)
      shadePush a .flat Profile.first solid
      refine bottom_flat R (by omega) (by omega) ?_
      intro j l u;simpa [d.full _ l (by omega)] using a _ l (by omega)
    have v:=d.agree n (by omega) (by omega) d.en
    have r:=ih _ (by omega) (d.pop (by omega)) (fun j l u=>a _ l (by omega))
    by_cases p : L n
    · have :=v.mp p;shadePush a .pairs solid solid;exact r
    have :=mt v.mpr p;shadePush a .pairs Profile.first Profile.first;exact r

theorem side (d : Ripple L h n) (lb : b+4≤h) (lo : 1≤t) (hi : t<h)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j) True (L j ∧ j≠t) True) :
    Good f .sidepair n := by
  have :=R.lo
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=R.lo;have :=d.lo;have :=d.hi;have :=d.ev;have :=d.en
    have :=(R.hi n (by omega)).mpr (by omega)
    have :=(R.hi (n-1) (by omega)).mpr (by omega)
    by_cases b : h=n
    · subst n
      have :=d.miss;have :=d.full (h-1) (by omega) (by omega)
      by_cases t' : t=h-1
      · shadePush a .flat Profile.first Profile.first
        refine bottom_flat R (by omega) (by omega) ?_
        intro j l u;simpa [d.full _ l (by omega),show j≠t by omega] using a _ l (by omega)
      shadePush a .hgap Profile.first solid
      refine bottom_hgap R (by omega) (by omega) lo (by omega) ?_
      intro j l u;simpa [d.full _ l (by omega)] using a _ l (by omega)
    have v:=d.agree n (by omega) (by omega) d.en
    have r:=ih _ (by omega) (d.pop (by omega)) (fun j l u=>a _ l (by omega))
    by_cases p : L n
    · have :=v.mp p;shadePush a .sidepair solid solid;exact r
    have :=mt v.mpr p;shadePush a .sidepair Profile.first Profile.first;exact r

theorem lower (d : Ripple L h n) (lb : b+4≤h) (lo : b≤t ∧ t≠b+1) (hi : t≤n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j ∧ j≠t) True (L j) True) :
    Good f .pg n := by
  have :=R.lo
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have :=R.lo;have :=d.lo;have :=d.hi;have :=d.ev;have :=d.en
    have :=(R.hi n (by omega)).mpr (by omega)
    have :=(R.hi (n-1) (by omega)).mpr (by omega)
    by_cases b : h=n
    · subst n
      have :=d.miss;have :=d.full (h-1) (by omega) (by omega)
      by_cases u : t≤h-2
      · shadePush a .pafter Profile.first solid
        refine bottom_pafter R (by omega) (by omega) lo u ?_
        intro j l w;simpa [d.full _ l (by omega)] using a _ l (by omega)
      have q : Good f .flat (h-2) := by
        refine bottom_flat R (by omega) (by omega) ?_
        intro j l w;simpa [d.full _ l (by omega),show j≠t by omega] using a _ l (by omega)
      by_cases i : t=h
      · shadePush a .flat Profile.pair solid;exact q
      shadePush a .flat Profile.first behindH;exact q
    have v:=d.agree n (by omega) (by omega) d.en
    by_cases u : t≤n-2
    · have q:=ih _ (by omega) (d.pop (by omega)) u (fun j l u=>a _ l (by omega))
      by_cases p : L n
      · have :=v.mp p;shadePush a .pg solid solid;exact q
      have :=mt v.mpr p;shadePush a .pg Profile.first Profile.first;exact q
    have q : Good f .pairs (n-2) := by
      refine plain R (d.pop (by omega)) lb ?_
      intro j l w;simpa [show j≠t by omega] using a _ l (by omega)
    by_cases p : L n
    · have :=v.mp p
      by_cases i : t=n
      · shadePush a .pairs behindH solid;exact q
      shadePush a .pairs solid behindH;exact q
    have :=mt v.mpr p
    by_cases i : t=n
    · shadePush a .pairs Profile.pair Profile.first;exact q
    shadePush a .pairs Profile.first Profile.pair;exact q

theorem shortUpper (d : Ripple L h n) (lb : b+4≤h) (lo : b≤t ∧ t≠b+1) (hi : t≤n-2) (o : ¬L n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j ∧ j≠t) True (L j) True) :
    Good f .pp n := by
  have :=R.lo;have :=d.lo;have :=d.hi;have :=d.ev;have :=d.en
  have :=(R.hi n (by omega)).mpr (by omega)
  have :=(R.hi (n-1) (by omega)).mpr (by omega)
  by_cases b : h=n
  · subst n
    have :=d.full (h-1) (by omega) (by omega)
    shadePush a .pafter Profile.first solid
    refine bottom_pafter R (by omega) (by omega) lo hi ?_
    intro j l w;simpa [d.full _ l (by omega)] using a _ l (by omega)
  have :=mt (d.agree _ (by omega) (by omega) d.en).mpr o
  shadePush a .pg Profile.first Profile.first
  exact lower R (d.pop (by omega)) lb lo hi (fun j l u=>a _ l (by omega))

theorem north (l : b+4≤n) (e : n%2=0)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j) True (j<n) (j<n)) :
    Good f .north n := by
  have :=R.lo; have :=(R.hi n (by omega)).mpr (by omega)
  have :=(R.hi (n-1) (by omega)).mpr (by omega)
  shadePush a .flat Lake.blank solid
  refine bottom_flat R (by omega) (by omega) ?_
  intro j l u;simpa [show j<n by omega] using a _ l (by omega)

theorem diagonal (l : b+4≤n) (e : n%2=0) (lo : b≤t ∧ t≠b+1) (hi : t≤n-2)
    (a : ∀ j, 1≤j → j≤n →
      Glyph (f j) (Q j ∧ j≠t ∧ j<n-1) (j≠n-1) (j=n) True) :
    Good f .d9 n := by
  have :=R.lo; have :=(R.hi n (by omega)).mpr (by omega)
  have :=(R.hi (n-1) (by omega)).mpr (by omega)
  shadePush a .dp behindH dropD
  refine bottom_dp R (by omega) (by omega) lo hi ?_
  intro j l u;simpa [show j<n-1 by omega,show j≠n-1 by omega,show j≠n by omega] using a _ l (by omega)

theorem wall (l : b+4≤n) (e : n%2=0) (lo : 2≤t) (hi : t<n)
    (a : ∀ j, 1≤j → j≤n → Glyph (f j) (Q j) True False (j≠t)) :
    Good f .dk n := by
  have :=R.lo; have :=(R.hi n (by omega)).mpr (by omega)
  have :=(R.hi (n-1) (by omega)).mpr (by omega)
  by_cases b : t=n-1
  · shadePush a .nend Profile.first Lake.blank
    refine bottom_nend R (by omega) (by omega) ?_
    intro j l u;simpa [show j≠t by omega] using a _ l (by omega)
  shadePush a .ng Profile.first Profile.first
  exact bottom_ng R (by omega) (by omega) lo (by omega) (fun j l u=>a _ l (by omega))

#print axioms shortUpper
#print axioms diagonal
#print axioms wall


end Shade
end
end Screen.DuoPass.FifthHigh

