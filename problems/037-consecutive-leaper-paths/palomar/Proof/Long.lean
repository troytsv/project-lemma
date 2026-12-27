module

public import Proof.Links

@[expose] public section

namespace Thin.Wide.Long

/-- The two end chains reach the same contracted strand or overlap.
    In the latter case the entire overlap is rewired at once. -/
structure Data (r l t a p : Int) : Prop where
  dim : Size r l t
  low : r-1≤l
  high : r-1≤t
  left : 2*r-2*a≤l
  left' : l≤2*r-2*a+1
  right : t=2*p
  meet : a≤p
  first : 1≤a

inductive Wire (r l t a p : Int) : Int → Int → Int → Prop where
  | west : Wire r l t a p (2*a) (r-l) (-l)
  | rise (x : Int) (lo : -l≤x) (hi : x< -1) : Wire r l t a p x (x+r+1) (x+1)
  | exit : Wire r l t a p (-1) r (2*r+1)
  | east : Wire r l t a p (2*p+2*r+3) (3*r+3+t) (4*r+3+t)
  | fall (x : Int) (lo : 4*r+4<x) (hi : x<4*r+4+t) :
      Wire r l t a p x (x-r-1) (x-1)
  | stop : Wire r l t a p (4*r+4) (3*r+3) (2*r+2)
  | first : Wire r l t a p 0 (r+1) 1
  | last (g : p<r) : Wire r l t a p (4*r+2) (3*r+2) (4*r+3)
  | small (i : Int) (lo : 1≤i) (hi : i<a) :
      Wire r l t a p (2*i) (2*i-r) (2*i+1)
  | large (i : Int) (lo : p<i) (hi : i<r) :
      Wire r l t a p (2*i+2*r+2) (2*i+3*r+3) (2*i+2*r+3)
  | across (i : Int) (lo : p≤i) (hi : i<r) :
      Wire r l t a p (2*i+1) (2*i+r+2) (2*i+2)
  | back (i : Int) (lo : 0≤i) (hi : i<a) :
      Wire r l t a p (2*i+2*r+3) (2*i+r+3) (2*i+2*r+4)
  | bridge0 (i : Int) (lo : a≤i) (hi : i<p) :
      Wire r l t a p (2*i+1) (2*i+r+2) (2*i+2*r+3)
  | bridge1 (i : Int) (lo : a≤i) (hi : i<p) :
      Wire r l t a p (2*i+2) (2*i+r+3) (2*i+2*r+4)

variable {r l t a p : Int}

theorem Data.limits (d : Data r l t a p) :
    3≤r ∧ 2≤l ∧ 2≤t ∧ 1≤a ∧ a≤p ∧ p≤r := by
  obtain ⟨⟨hr,_,_,_,_⟩,_,_,_,_,_,_,_⟩ := d
  omega

theorem chain (d : Data r l t a p) : Left r l a (Wire r l t a p) :=
  ⟨by have := d.limits; omega,.west,Wire.rise,.exit⟩

set_option maxHeartbeats 12000000 in
private theorem compare {x y z u v w : Int} (d : Data r l t a p)
    (e : Wire r l t a p x y z) (f : Wire r l t a p u v w) :
    (y=v → x=u ∧ z=w) ∧ (x=u → y=v) ∧ (z=w → y=v) ∧ (x=w → ¬core r x) := by
  obtain ⟨⟨_,_,_,_,_⟩,_,_,_,_,_,_,_⟩ := d
  unfold core
  cases e <;> cases f <;> omega

set_option maxHeartbeats 1200000 in
theorem slots (d : Data r l t a p) :
    Slots r l t (Wire r l t a p) (fun x => ¬core r x) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y z e
    obtain ⟨⟨_,_,_,_,_⟩,_,_,_,_,_,_,_⟩ := d
    unfold inside leg
    cases e <;> omega
  · intro x y z u v e f
    exact (compare d e f).1 rfl
  intro x y z u v w e f
  exact (compare d e f).2

theorem cover (d : Data r l t a p) (x : Int) (b : core r x) :
    Port (Wire r l t a p) x := by
  apply (slots d).port (fun h => h b)
  have := d.limits
  unfold core at b
  by_cases start : x<2*a
  · by_cases j : x<2
    · exact ⟨_,_,_,.first,by omega⟩
    exact ⟨_,_,_,.small (x/2) (by omega) (by omega),by omega⟩
  by_cases left : x<2*r+2
  · by_cases west : x=2*a
    · rw [west]; exact ⟨_,pin.first .west⟩
    by_cases exit : x=2*r+1
    · rw [exit]; exact ⟨_,pin.last .exit⟩
    let i := (x-1)/2
    have c : a≤i ∧ i<r := by unfold i; omega
    by_cases o : p≤i
    · exact ⟨_,_,_,.across i o c.2,by unfold i; omega⟩
    rcases (show x=2*i+1 ∨ x=2*i+2 by unfold i; omega) with h|h <;> rw [h]
    · exact ⟨_,pin.first (.bridge0 i c.1 (by omega))⟩
    exact ⟨_,pin.first (.bridge1 i c.1 (by omega))⟩
  by_cases right : x≤2*p+2*r+3
  · by_cases end0 : x=2*r+2
    · rw [end0]; exact ⟨_,pin.last .stop⟩
    by_cases end1 : x=2*p+2*r+3
    · rw [end1]; exact ⟨_,pin.first .east⟩
    let i := (x-2*r-3)/2
    have c : 0≤i ∧ i<p := by unfold i; omega
    by_cases o : i<a
    · exact ⟨_,_,_,.back i c.1 o,by unfold i; omega⟩
    rcases (show x=2*i+2*r+3 ∨ x=2*i+2*r+4 by unfold i; omega) with h|h <;> rw [h]
    · exact ⟨_,pin.last (.bridge0 i (by omega) c.2)⟩
    exact ⟨_,pin.last (.bridge1 i (by omega) c.2)⟩
  by_cases fin : 4*r+2≤x
  · exact ⟨_,_,_,.last (by omega),by omega⟩
  exact ⟨_,_,_,.large (x/2-r-1) (by omega) (by omega),by omega⟩

theorem outer (d : Data r l t a p) (x : Int) (lo : 4*r+4≤x) (hi : x<4*r+4+t) :
    Joint (Wire r l t a p) x := by
  apply (slots d).joint
  · by_cases e : x=4*r+4
    · subst x; exact ⟨_,_,.stop⟩
    exact ⟨_,_,.fall x (by omega) hi⟩
  by_cases e : x=4*r+3+t
  · subst x; exact ⟨_,_,.east⟩
  have f : Wire r l t a p (x+1) (x+1-r-1) (x+1-1) := .fall _ (by omega) (by omega)
  rw [show x+1-1=x by omega] at f
  exact ⟨_,_,f⟩

end Thin.Wide.Long
