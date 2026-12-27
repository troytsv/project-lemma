import CoastPassBasis
import CrestPassSettle
namespace Screen.Coast.Shear
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile
open Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j x y t m s b d : Nat} {P : Board} {f : Nat → Joint}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000


def tags : List (Nat × Nat × Nat) :=
  [(176,0,0), (176,1,1), (176,2,0), (177,2,1), (178,0,1), (178,1,0),
   (179,2,0), (689,1,0), (691,0,0), (691,2,0), (692,0,1), (730,1,1), (731,1,0)]

theorem cyclesOK : (tags.all fun p => glyphs.all fun u => glyphs.all fun v =>
    let l := space u.q + space v.q
    let r := space u.h + space v.h
    if l≤p.2.1 ∧ r≤p.2.2 then
      decide ((stride u v p.1,p.2.1-l,p.2.2-r) ∈ tags)
    else true) = true := by decide +kernel

theorem tailsOK : (tags.all fun p => glyphs.all fun u => glyphs.all fun v =>
    glyphs.all fun w =>
      if !w.q && space u.q + space v.q == p.2.1 &&
          space u.h + space v.h + space w.h == p.2.2 then
        doneAt u v w ⟨true,true,true⟩ p.1 == 1
      else true) = true := by decide +kernel

theorem step {u v : Joint} (z : (s,b + (space u.q + space v.q), d + (space u.h + space v.h)) ∈ tags)
    (hu : u ∈ glyphs) (hv : v ∈ glyphs) : (stride u v s,b,d) ∈ tags := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cyclesOK _ z) _ hu) _ hv
  simpa only [ite_eq_left (And.intro (Nat.le_add_left _ _) (Nat.le_add_left _ _)),
    decide_eq_true_eq,Nat.add_sub_cancel] using g

theorem last {u v w : Joint}
    (z : (s, space u.q + space v.q, space u.h + space v.h + space w.h) ∈ tags)
    (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs) (miss : w.q = false) :
    doneAt u v w ⟨true,true,true⟩ s = 1 := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp tailsOK _ z) _ hu) _ hv) _ hw
  simpa only [miss,Bool.not_false,BEq.rfl,Bool.and_self,↓reduceIte,beq_iff_eq] using t

#print axioms step
#print axioms last
end
end Screen.Coast.Shear

