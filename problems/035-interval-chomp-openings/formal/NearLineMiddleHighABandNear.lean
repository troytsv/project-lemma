import NearLineMiddleHighABandSpec
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c i j x y z b r t : Nat} {P : Board}

namespace Mid

theorem swap (a c : Nat) (P : Board) (x y : Nat) :
    duo a c P x y = duo a c P y x := by
  funext z;apply propext;rw [duoEq,duoEq]; exact and_congr_right (fun _ => and_comm)

theorem meetC (s : Size a c) (hall : HallLaw a c) (f : Frame a c P) (b : P a)
    (zone : ∀ z, P z → z<2*a+k a c ∨ 3*a≤z ∧ z<3*a+k a c)
    (e : above a P%2=0) (g : T a P a%2=0) (d : P (2*a))
    (l : 2*a≤x) (h : x<3*a) (p : P x) : ¬Loss a c off (cut a c P x) := by
  have := s.offset;have := s.width
  unfold T at g
  rw [show 2*a+a=3*a by omega] at g
  have pairC (y : Nat) (i : 2*a<y) (j : y<3*a) (q : P y) : pair a c P (2*a) y := by
    apply both d q (by omega) (by omega) (by omega)
    refine hall.near (duoFrame f (by omega) (by omega)) ?_ ?_ (fun t=>t.1.2 (.inl rfl)) ?_ ?_
    · intro z t; have := zone z t.1.1; have := t.1.2
      unfold D k at *;omega
    · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr b
    · unfold above duo
      rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact e
    have := duoCount (a:=a) d q (by omega) (l:=2*a) (r:=3*a) (by omega) (by omega)
      (by omega) (by omega) (by omega) c
    unfold T; rw [show 2*a+a=3*a by omega]; omega
  intro t
  apply (recursion.mp t).2
  by_cases i : x=2*a
  · subst x
    obtain ⟨y,i,j,q,r⟩ := popOther l h p g
    exact ⟨_,(pairC y (by omega) j q).1⟩
  exact ⟨_,(pairC x (by omega) h p).2⟩

structure Rail (a c : Nat) (P : Board) : Prop where
  frame : Frame a c P
  zone : ∀ z, P z → z<2*a+k a c
  left : pairs P a (a+(c-2))
  row : pairs P (2*a) (2*a+(c-2))
  last : ¬P (2*a-1)
  count : above a P%2=0
  even : T a P a%2=0
  fst : ∀ z, P z → 2*a≤z → P (2*a)

theorem Rail.free (s : Size a c) (hl : HighLaw a c) (u : Rail a c P) : Hall.AFree a c P := by
  have := s.offset; have := s.width; have := s.even
  apply Hall.classify s (lowLaw s) hl u.frame
  · rintro x l ⟨_,_,⟨_,b,v,m,h⟩|⟨_,_,_,p⟩⟩
    · have e := u.left (a+(b-1)) (by omega) (by omega) (by omega)
      rw [show a+(b-1)+1=a+b by omega] at e
      exact m.2 _ (by omega) (e.mpr m.1)
    exact u.last p
  intro r h w; have := w.shortOdd; have := u.left.even (by omega)
  unfold U at *; omega

theorem Rail.first (s : Size a c) (u : Rail a c P) (v : P (2*a)) : P a := by
  have := s.offset; have := s.width
  exact u.frame.field.2.2 _ v _ (.inr (by omega)) (by unfold D;omega)

theorem slice (s : Size a c) (p : duo a c P x y z) (l : a≤x) (_b : 2*a≤z)
    (h : z<2*a+k a c) : z<x+a := by
  have := s.offset; have := s.width; have := p.1.2
  unfold k at h; unfold D at *; omega

theorem prefixC (s : Size a c) (l : a≤x) (h : x<2*a) (i : a≤y) (j : y<2*a)
    (m : 2*a≤z) (n : z<2*a+k a c) :
    duo a c P x y z ↔ P z ∧ z<min x y+a := by
  have := s.offset; have := s.width
  rw [duoEq]; apply and_congr_right; intro _
  unfold k at n;unfold D;omega
end Mid
end
end NearPass.Band
