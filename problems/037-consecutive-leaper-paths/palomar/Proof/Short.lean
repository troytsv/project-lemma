module

public import Proof.Links

@[expose] public section

namespace Thin.Wide.Short

/-- For a short fringe put all l added columns on the left.
    The switch at index zero is the only switch that needs a choice. -/
structure Data (r l a : Int) : Prop where
  step : 3≤r
  left : 0≤l
  end' : l<2*r
  start : 2*r-2*a≤l
  stop : l≤2*r-2*a+1

inductive Wire (r l a : Int) (sw : Bool) : Int → Int → Int → Prop where
  | enter (h : 0<l) : Wire r l a sw (2*a) (r-l) (-l)
  | next (x : Int) (lo : -l≤x) (hi : x< -1) : Wire r l a sw x (x+r+1) (x+1)
  | exit (h : 0<l) : Wire r l a sw (-1) r (2*r+1)
  | base0 (w : l=0) : Wire r l a sw 0 r (2*r)
  | base1 (w : l=0) : Wire r l a sw 1 (r+1) (2*r+1)
  | cross0 (w : 0<l) (b : sw=true) : Wire r l a sw 0 (r+1) (2*r+2)
  | cross1 (w : 0<l) (b : sw=true) : Wire r l a sw 1 (r+2) (2*r+3)
  | left (w : 0<l) (b : sw=false) : Wire r l a sw 0 (r+1) 1
  | right (w : l=0 ∨ sw=false) : Wire r l a sw (2*r+2) (3*r+3) (2*r+3)
  | last : Wire r l a sw (4*r+2) (3*r+2) (4*r+3)
  | rail0 (i : Int) (lo : 1≤i) (hi : i<a) : Wire r l a sw (2*i) (2*i+r+1) (2*i+2*r+2)
  | rail1 (i : Int) (lo : 1≤i) (hi : i<a) : Wire r l a sw (2*i+1) (2*i+r+2) (2*i+2*r+3)
  | tilt0 (i : Int) (lo : a≤i) (hi : i<r) : Wire r l a sw (2*i+1) (2*i+r+1) (2*i+2*r+2)
  | tilt1 (i : Int) (lo : a≤i) (hi : i<r) : Wire r l a sw (2*i+2) (2*i+r+2) (2*i+2*r+3)

variable {r l a : Int} {sw : Bool}

theorem Data.positive (h : Data r l a) : 1≤a ∧ a≤r := by obtain ⟨_,_,_,_,_⟩ := h; omega

theorem chain (h : 0<l) : Left r l a (Wire r l a sw) :=
  ⟨h,.enter h,Wire.next,.exit h⟩

set_option maxHeartbeats 10000000 in
private theorem compare {x y z u v w : Int} (d : Data r l a)
    (e : Wire r l a sw x y z) (f : Wire r l a sw u v w) :
    (y=v → x=u ∧ z=w) ∧ (x=u → y=v) ∧ (z=w → y=v) ∧ (x=w → ¬core r x) := by
  obtain ⟨hr,lh,le,lo,hi⟩ := d
  unfold core
  cases e <;> cases f <;> first | omega | (cases sw <;> simp_all <;> omega)

set_option maxHeartbeats 1200000 in
theorem slots (d : Data r l a) : Slots r l 0 (Wire r l a sw) (fun x => ¬core r x) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y z e
    obtain ⟨hr,lh,le,lo,hi⟩ := d
    unfold inside leg
    cases e <;> omega
  · intro x y z u v e f
    exact (compare d e f).1 rfl
  intro x y z u v w e f
  exact (compare d e f).2

theorem cover (d : Data r l a) (x : Int) (b : core r x) :
    Port (Wire r l a sw) x := by
  apply (slots d).port (fun h => h b)
  have ⟨ap,ar⟩ := d.positive
  obtain ⟨hr,lh,le,lo,hi⟩ := d
  unfold core at b
  by_cases small : x<2*a
  · by_cases first : x<2
    · rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
      · by_cases e : l=0
        · exact ⟨_,pin.first (.base0 e)⟩
        cases sw
        · exact ⟨_,pin.first (.left (by omega) rfl)⟩
        exact ⟨_,pin.first (.cross0 (by omega) rfl)⟩
      by_cases e : l=0
      · exact ⟨_,pin.first (.base1 e)⟩
      cases sw
      · exact ⟨_,pin.last (.left (by omega) rfl)⟩
      exact ⟨_,pin.first (.cross1 (by omega) rfl)⟩
    let j := x/2
    have g : 1≤j ∧ j<a := by dsimp [j]; omega
    rcases (show x=2*j ∨ x=2*j+1 by dsimp [j]; omega) with h|h <;> rw [h]
    · exact ⟨_,pin.first (.rail0 _ g.1 g.2)⟩
    exact ⟨_,pin.first (.rail1 _ g.1 g.2)⟩
  by_cases half : x<2*r+2
  · by_cases e : l=0
    · rcases (show x=2*r ∨ x=2*r+1 by omega) with rfl|rfl
      · exact ⟨_,pin.last (.base0 e)⟩
      exact ⟨_,pin.last (.base1 e)⟩
    by_cases a0 : x=2*a
    · rw [a0]; exact ⟨_,pin.first (.enter (by omega))⟩
    by_cases a1 : x=2*r+1
    · rw [a1]; exact ⟨_,pin.last (.exit (by omega))⟩
    let j := (x-1)/2
    have g : a≤j ∧ j<r := by dsimp [j]; omega
    rcases (show x=2*j+1 ∨ x=2*j+2 by dsimp [j]; omega) with h|h <;> rw [h]
    · exact ⟨_,pin.first (.tilt0 _ g.1 g.2)⟩
    exact ⟨_,pin.first (.tilt1 _ g.1 g.2)⟩
  by_cases second : x<2*r+4
  · by_cases e : l=0 ∨ sw=false
    · exact ⟨_,_,_,.right e,by omega⟩
    have h : l≠0 := fun w => e (.inl w)
    have s : sw=true := by cases sw; exact False.elim (e (.inr rfl)); rfl
    rcases (show x=2*r+2 ∨ x=2*r+3 by omega) with rfl|rfl
    · exact ⟨_,pin.last (.cross0 (by omega) s)⟩
    exact ⟨_,pin.last (.cross1 (by omega) s)⟩
  by_cases fin : 4*r+2≤x
  · exact ⟨_,_,_,.last,by omega⟩
  let i := x/2-r-1
  have g : 1≤i ∧ i<r := by dsimp [i]; omega
  rcases (show x=2*i+2*r+2 ∨ x=2*i+2*r+3 by dsimp [i]; omega) with h|h <;> rw [h]
  · by_cases k : i<a
    · exact ⟨_,pin.last (.rail0 _ g.1 k)⟩
    exact ⟨_,pin.last (.tilt0 _ (by omega) g.2)⟩
  by_cases k : i<a
  · exact ⟨_,pin.last (.rail1 _ g.1 k)⟩
  exact ⟨_,pin.last (.tilt1 _ (by omega) g.2)⟩

end Thin.Wide.Short
