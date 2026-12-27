module

public import Proof.PeelBox

@[expose] public section

namespace Thin.Crown
open ThinWrap
abbrev Corner := Bool × Bool
abbrev Graph := V → V → Prop

def box (h : Int) (p : V) :=
  0≤p.1 ∧ p.1≤2*h ∧ 0≤p.2 ∧ p.2≤2*h ∧ (p.1+p.2)%2=1

def deep (h : Int) (p : V) :=
  2≤p.1 ∧ p.1≤2*h-2 ∧ 2≤p.2 ∧ p.2≤2*h-2 ∧ (p.1+p.2)%2=1

def flip (n : Int) (b : Bool) (i : Int) := if b then n-i else i

/-- From the specified corner, optionally interchanging coordinates. -/
def atC (h : Int) (c : Corner) (swap : Bool) (x y : Int) : V :=
  (flip (2*h) c.1 (if swap then y else x),flip (2*h) c.2 (if swap then x else y))

def inset (p : V) : V := (p.1+2,p.2+2)
def remove (p : V) : V := (p.1-2,p.2-2)

def End (h : Int) (A : Corner → Prop) (p : V) :=
  ∃ c s, A c ∧ p=atC h c s 0 1

def Double (E : Graph) (p : V) := ∃ x y, x≠y ∧ E p x ∧ E p y

def Single (E : Graph) (p : V) := ∃ x, E p x ∧ ∀ y, E p y → y=x

structure Forest (h : Int) (E : Graph) : Prop where
  rev : ∀ ⦃p q⦄, E p q → E q p
  step : ∀ ⦃p q⦄, E p q → box h p ∧ diag p q
  limit : ∀ ⦃p q u v⦄, E p u → E p v → u≠v → E p q → q=u ∨ q=v
  exit : ∀ P : V → Prop, (∃ p, P p) →
    (∀ p, P p → ∃ x y, x≠y ∧ E p x ∧ E p y ∧ P x ∧ P y) → False

structure Layer (h : Int) (A : Corner → Prop) (E : Graph) : Prop extends Forest h E where
  full : ∀ ⦃p⦄, box h p → ¬End h A p → Double E p
  edge : 3≤h → ∀ c s, A c → Single E (atC h c s 0 1)

variable {h : Int} {p q : V} {E : Graph}

theorem paired {x y : V} (d : Double E p)
    (f : ∀ z, E p z → z=x ∨ z=y) : E p x ∧ E p y := by
  obtain ⟨u,v,n,a,b⟩ := d
  rcases f u a with rfl|rfl <;> rcases f v b with rfl|rfl <;> first | contradiction | exact ⟨a,b⟩ | exact ⟨b,a⟩

theorem forbid {x y : V} (one : Single E p) (a : E p x) (b : E p y) : x=y := by
  obtain ⟨u,_,f⟩ := one
  exact (f _ a).trans (f _ b).symm

@[simp] theorem remove_inset (p : V) : remove (inset p)=p := by simp [remove,inset]
@[simp] theorem inset_remove (p : V) : inset (remove p)=p := by simp [remove,inset]

theorem inset_inj : inset p=inset q → p=q := by
  intro e; simpa using congrArg remove e

theorem in_box : box (h-2) p ↔ deep h (inset p) := by simp only [box,deep,inset];omega

theorem deep_box (t : deep h p) : box h p := by unfold box deep at *;omega

theorem in_diag : diag p q ↔ diag (inset p) (inset q) := by
  simp only [diag,inset]; omega

def next (h : Int) (E : Graph) (p q : V) :=
  box (h-2) p ∧ box (h-2) q ∧ E (inset p) (inset q)

theorem Forest.shrink (t : Forest h E) : Forest (h-2) (Crown.next h E) := by
  refine ⟨fun _ _ u => ⟨u.2.1,u.1,t.rev u.2.2⟩,fun _ _ u => ⟨u.1,in_diag.mpr (t.step u.2.2).2⟩,?_,?_⟩
  · intro p q u v a b n e
    exact (t.limit a.2.2 b.2.2 (fun z => n (inset_inj z)) e.2.2).imp inset_inj inset_inj
  rintro P ⟨p,hp⟩ w
  apply t.exit (fun q => P (remove q)) ⟨inset p,by simpa⟩
  intro q hq
  obtain ⟨x,y,n,u,v,a,b⟩ := w (remove q) hq
  exact ⟨inset x,inset y,fun e => n (inset_inj e),by simpa using u.2.2,by simpa using v.2.2,
    by simpa,by simpa⟩

theorem inner_pair (b : box (h-2) p) (d : Double E (inset p))
    (all : ∀ y, E (inset p) y → deep h y) : Double (next h E) p := by
  obtain ⟨u,v,n,a,c⟩ := d
  exact ⟨remove u,remove v,fun e => n (by simpa using congrArg inset e),
    ⟨b,in_box.mpr (by simpa using all u a),by simpa⟩,⟨b,in_box.mpr (by simpa using all v c),by simpa⟩⟩

theorem Forest.inner_end (x : Forest h E) (b : box (h-2) p) (d : Double E (inset p))
    (w : E (inset p) q) (outside : ¬deep h q)
    (only : ∀ y, E (inset p) y → ¬ deep h y → y=q) :
    Single (next h E) p := by
  obtain ⟨u,v,n,a,c⟩ := d
  have other : ∃ y, E (inset p) y ∧ y≠q := by
    by_cases s : u=q
    · exact ⟨v,c,fun e => n (s.trans e.symm)⟩
    exact ⟨u,a,s⟩
  obtain ⟨y,j,ne⟩ := other
  have f : deep h y := Classical.byContradiction (fun o => ne (only _ j o))
  refine ⟨remove y,⟨b,in_box.mpr (by simpa),by simpa⟩,?_⟩
  intro z e
  have u := (x.limit j w ne e.2.2).resolve_right (fun eq => outside (eq ▸ in_box.mp e.2.1))
  simpa using congrArg remove u

end Thin.Crown
