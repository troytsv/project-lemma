import NearLineMiddlePassCoreC
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Core.dPair (s : Size a c) (f : Core a c i P)
    (l : (c-2)+(c-1)<z) (r : z≤a-3) (j : c-1≤t) (u : t<i)
    (w : i=a-4 → z≤i-1) (h : z-(c-1)≤t) (v : t<z)
    (q : (z≤i ∧ z%2=0) ∨ (i<z ∧ z%2=1)) :
    pair a c P (a+z) (3*a+t) := by
  have := s.width;have := s.offset;have := s.even;have := f.odd
  let Q := finish a c P z (3*a+t)
  have p := (f.trialD s l r (by omega : 3*a≤3*a+t) (by intro e;have := w e;omega)).mpr (by omega)
  have frame : Frame a c Q := duoFrame f.toFrame (by omega) (by omega)
  apply reverseB s (by omega) (by omega) (by omega) (f.fullB _ (by omega) (by omega)) p.1 p.2
  apply (f.block s (by omega) r frame (fun _ h=>h.1) (fun _ j h=>survives h (by omega) (by omega))).mpr
  constructor
  · have cnt : T a Q a=T a (trial a c P z) a := cPop (by omega) (.inr (by omega))
    have c' := f.countC s (by omega) r
    split at c' <;> omega
  have cnt : pop Q (3*a) (3*a+z)+1=pop (trial a c P z) (3*a) (3*a+z) :=
    dPop (by omega) (by omega) (by omega) p
  have := f.countD s l r w
  omega

theorem Core.dReply (s : Size a c) (f : Core a c i P)
    (j : c-1≤t) (u : t<i) (e : i=a-4 → t<i-1) :
    ∃ z, pair a c P (a+z) (3*a+t) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  have := f.long s;have := f.hi; have := f.odd
  by_cases n : t=i-1
  · exact ⟨_,f.dPair (z:=i+2) s (by omega) (by omega) j u (by omega)
      (by omega) (by omega) (by omega)⟩
  exact ⟨_, f.dPair (z:=max (2*(c-1)) (t+2-t%2)) s (by omega) (by omega) j u
    (by omega) (by omega) (by omega) (by omega)⟩

#print axioms Core.dReply

end
end NearPass.Fold
