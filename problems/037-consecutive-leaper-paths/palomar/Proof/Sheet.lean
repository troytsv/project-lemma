/- A local diagram has one column coordinate for a mark, and one for
   an auxiliary. Labels may be negative until we translate the board.
   Keeping the actual label prevents two links spending the same square. -/
module

@[expose] public section

namespace Thin.Wide

abbrev Lines := Int → Int → Int → Prop

def core (r x : Int) := 0 ≤ x ∧ x < 4*r+4
def inside (r l t x : Int) := -l ≤ x ∧ x < 4*r+4+t
def leg (r x y : Int) := x+r=y ∨ x+r+1=y ∨ y+r=x ∨ y+r+1=x
def pin (R : Lines) (x y : Int) := ∃ u v, R u y v ∧ (x=u ∨ x=v)
def used (R : Lines) (y : Int) := ∃ x z, R x y z
def Along (R : Lines) (P : Int → Prop) :=
  ∀ ⦃x y z⦄, R x y z → (P x ↔ P z)
def Passive (R : Lines) (x : Int) := ∀ y, ¬pin R x y
def Port (R : Lines) (x : Int) := ∃ y, ∀ w, pin R x w ↔ w=y
def Joint (R : Lines) (x : Int) := ∃ y z, y≠z ∧ ∀ w, pin R x w ↔ w=y ∨ w=z

structure Sound (r l t : Int) (R : Lines) : Prop where
  legal : ∀ ⦃x y z⦄, R x y z → inside r l t x ∧ inside r l t y ∧
    inside r l t z ∧ x≠z ∧ leg r x y ∧ leg r z y
  unique : ∀ ⦃x y z a b⦄, R x y z → R a y b → x=a ∧ z=b

/-- Each end occurs at most once in each role. Only internal vertices
    may be used in both roles. -/
structure Slots (r l t : Int) (R : Lines) (inner : Int → Prop) : Prop extends
    Sound r l t R where
  roles : ∀ ⦃x y z a b c⦄, R x y z → R a b c →
    (x=a → y=b) ∧ (z=c → y=b) ∧ (x=c → inner x)

variable {r l t x y z : Int} {R : Lines} {inner : Int → Prop}

theorem pin.first (h : R x y z) : pin R x y := ⟨x,z,h,.inl rfl⟩
theorem pin.last (h : R x y z) : pin R z y := ⟨x,z,h,.inr rfl⟩

theorem pin.label (g : Sound r l t R) (h : pin R x y) :
    inside r l t x ∧ inside r l t y ∧ leg r x y := by
  obtain ⟨a,b,h,p⟩ := h
  obtain ⟨u,v,w,_,d,e⟩ := g.legal h
  rcases p with rfl|rfl
  · exact ⟨u,v,d⟩
  exact ⟨w,v,e⟩

theorem pin.ends (g : Sound r l t R) {u : Int} (h : R x y z) :
    pin R u y ↔ u=x ∨ u=z := by
  constructor
  · rintro ⟨a,b,q,e⟩
    obtain ⟨rfl,rfl⟩ := g.unique h q
    exact e
  exact fun e => ⟨x,z,h,e⟩

theorem Slots.port (g : Slots r l t R inner) (ext : ¬ inner x)
    (ex : ∃ y, pin R x y) : Port R x := by
  obtain ⟨v,hv⟩ := ex
  refine ⟨v, fun w => ⟨?_, by rintro rfl; exact hv⟩⟩
  obtain ⟨a,b,q,h⟩ := hv
  rintro ⟨c,d,p,e⟩
  rcases e with rfl|rfl <;> rcases h with rfl|rfl
  · exact (g.roles p q).1 rfl
  · exact False.elim (ext ((g.roles p q).2.2 rfl))
  · exact False.elim (ext ((g.roles q p).2.2 rfl))
  · exact (g.roles p q).2.1 rfl

theorem Slots.joint (g : Slots r l t R inner)
    (src : ∃ y z, R x y z) (dst : ∃ u v, R u v x) : Joint R x := by
  obtain ⟨y,z,h⟩ := src
  obtain ⟨u,v,f⟩ := dst
  refine ⟨y,v,?_,fun w => ⟨?_,?_⟩⟩
  · rintro rfl
    exact (g.legal h).2.2.2.1 (g.unique h f).2.symm
  · rintro ⟨a,b,k,q⟩
    rcases q with rfl|rfl
    · exact .inl ((g.roles k h).1 rfl)
    exact .inr ((g.roles k f).2.1 rfl)
  rintro (rfl|rfl)
  · exact pin.first h
  exact pin.last f

def reflected (r : Int) (R : Lines) : Lines :=
  fun x y z => R (4*r+3-x) (4*r+3-y) (4*r+3-z)

theorem Sound.reflect (g : Sound r t l R) : Sound r l t (reflected r R) := by
  constructor
  · intro x y z h
    have a := g.legal h
    unfold inside leg at *
    omega
  intro x y z a b h k
  have e := g.unique h k
  omega

theorem pin.reflect : pin (reflected r R) x y ↔ pin R (4*r+3-x) (4*r+3-y) := by
  constructor
  · rintro ⟨a,b,h,e⟩
    exact ⟨_,_,h,by omega⟩
  rintro ⟨a,b,h,e⟩
  refine ⟨4*r+3-a,4*r+3-b,?_,by omega⟩
  unfold reflected
  rwa [show 4*r+3-(4*r+3-a)=a by omega, show 4*r+3-(4*r+3-b)=b by omega]

theorem Port.reflect (h : Port R (4*r+3-x)) : Port (reflected r R) x := by
  obtain ⟨y,h⟩ := h
  exact ⟨4*r+3-y,fun w => by rw [pin.reflect,h]; omega⟩

theorem Joint.reflect (h : Joint R (4*r+3-x)) : Joint (reflected r R) x := by
  obtain ⟨y,z,d,h⟩ := h
  exact ⟨4*r+3-y,4*r+3-z,by omega,fun w => by rw [pin.reflect,h]; omega⟩

theorem Passive.reflect (h : Passive R (4*r+3-x)) : Passive (reflected r R) x := by
  intro y k
  exact h _ (pin.reflect.mp k)

theorem Along.reflect {P : Int → Prop} (h : Along (reflected r R) P) :
    Along R (fun x => P (4*r+3-x)) := by
  intro x y z e
  apply h (y:=4*r+3-y)
  unfold reflected
  rwa [show 4*r+3-(4*r+3-x)=x by omega,show 4*r+3-(4*r+3-y)=y by omega,
    show 4*r+3-(4*r+3-z)=z by omega]

end Thin.Wide
