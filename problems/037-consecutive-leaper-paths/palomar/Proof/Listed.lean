module

public import Proof.Graft
public import Proof.Physical

@[expose] public section

namespace Thin
open Zebra

/-- Neighbours of the actual ordered list, in either order. Only a cycle
    also has the closing edge. No chord is counted as a listed edge. -/
def Link {h n m : ℕ} (c : Bool) (f : Fin m → Cell h n) (x y : Point) :=
  ∃ i j : Fin m, coords (f i) = x ∧ coords (f j) = y ∧
    ((i.val+1=j.val ∨ j.val+1=i.val) ∨
      (c=true ∧ ((i.val=0 ∧ j.val+1=m) ∨ (j.val=0 ∧ i.val+1=m))))

def Reads {h n m : ℕ} (A : Trace Point) (f : Fin m → Cell h n) :=
  A.n=m ∧ ∀ i, coords (f i) = A.f i.val

variable {r h n m t p : ℕ} {A C : Trace Point} {c : Bool} {x y : Point}

section General

variable {f : Fin m → Cell h n} {g : Fin p → Cell h (n+t)}

theorem record (hm : 0<m) (hf : Function.Injective f) : ∃ A, Reads A f := by
  let a (i : ℕ) := if b : i<m then coords (f ⟨i,b⟩) else (0,0)
  have ha (i : Fin m) : coords (f i) = a i.val := by simp only [a,dite_eq_left i.isLt]
  have u : ∀ ⦃i j⦄, i<m → j<m → a i=a j → i=j := by
    intro i j hi hj e
    exact congrArg Fin.val (hf (coords_inj
      (((ha ⟨i,hi⟩).trans e).trans (ha ⟨j,hj⟩).symm)))
  exact ⟨⟨m,a,hm,u⟩,rfl,ha⟩

theorem Reads.has (p : Reads A f) : A.Has x ↔ ∃ i, coords (f i) = x := by
  obtain ⟨m',e⟩ := p
  constructor
  · rintro ⟨i,u,v⟩
    exact ⟨⟨i,by omega⟩,(e _).trans v⟩
  rintro ⟨i,u⟩
  exact ⟨i.val,by omega,(e i).symm.trans u⟩

theorem Reads.link (p : Reads A f) : A.Bond c x y ↔ Link c f x y := by
  obtain ⟨m',e⟩ := p
  cases c
  · rw [Trace.bond_false]
    constructor
    · rintro ⟨i,j,a,b,d,g,h⟩
      exact ⟨⟨i,by omega⟩,⟨j,by omega⟩,(e _).trans g,(e _).trans h,.inl d⟩
    rintro ⟨i,j,g,h,d|⟨u,_⟩⟩
    · exact ⟨i.val,j.val,by omega,by omega,d,(e i).symm.trans g,(e j).symm.trans h⟩
    contradiction
  rw [Trace.bond_true]
  constructor
  · rintro ⟨i,j,a,b,d,g,h⟩
    unfold Around at d
    rw [m'] at d
    exact ⟨⟨i,by omega⟩,⟨j,by omega⟩,(e _).trans g,(e _).trans h,
      d.imp id (fun u => ⟨rfl,u⟩)⟩
  rintro ⟨i,j,g,h,d⟩
  refine ⟨i.val,j.val,by omega,by omega,?_,(e i).symm.trans g,(e j).symm.trans h⟩
  rw [m']
  exact d.imp id (fun u => u.2)

/-- A strict subsequence, with the first point fixed, and the last too
    when the old list is open. For cycles the closing edge may be replaced. -/
def Preserves (c : Bool) (t : ℕ) (f : Fin m → Cell h n) (g : Fin p → Cell h (n+t)) :=
  ∃ j : Fin m → Fin p, StrictMono j ∧
    (∀ i, i.val=0 → (j i).val=0) ∧
    (c=false → ∀ i, i.val+1=m → (j i).val+1=p) ∧
    ∀ i, coords (g (j i)) = shift t (coords (f i))

theorem Reads.preserves (u : Reads A f) (v : Reads C g) (em : A.Embeds C c (shift t)) :
    Preserves c t f g := by
  obtain ⟨m',e⟩ := u
  obtain ⟨p',d⟩ := v
  obtain ⟨j,strict,start,finish,y⟩ := em
  have s (i : Fin m) := y i.val (by omega)
  let φ (i : Fin m) : Fin p := ⟨j i.val,by have := (s i).1; omega⟩
  refine ⟨φ,fun i z h => strict i.val z.val h,?_,?_,?_⟩
  · intro i a
    change j i.val = 0
    rw [a,start]
  · intro a i b
    have e' : i.val=A.n-1 := by omega
    change j i.val + 1 = p
    rw [e',finish a]
    have := C.pos
    omega
  intro i
  rw [d,e]
  exact (s i).2

end General

variable {f : Fin m → Cell (3*r+1) n}

theorem Reads.inside (v : Reads A f) (a : A.Has x) : OnBoard r n x := by
  obtain ⟨i,rfl⟩ := v.has.1 a
  exact bounded _

theorem Link.jump (p : IsPath (Leap r) f) (z : c=true → Closes (Leap r) f)
    (u : Link c f x y) : Jump r x y := by
  obtain ⟨i,j,rfl,rfl,d⟩ := u
  rcases d with (g | g) | ⟨a,(⟨g,h⟩|⟨g,h⟩)⟩
  · exact p.2 i j g.symm
  · exact jump_symm (p.2 j i g.symm)
  · exact jump_symm ((z a).2 j i h g)
  exact (z a).2 i j h g

theorem Reads.closes (v : Reads A f) (a : A.Valid c (Jump r)) (l : 3≤m) (z : c=true) :
    Closes (Leap r) f := by
  refine ⟨l,?_⟩
  intro i j hi hj
  exact a (x:=coords (f i)) (y:=coords (f j))
    (v.link.2 ⟨i,j,rfl,rfl,.inr ⟨z,.inr ⟨hj,hi⟩⟩⟩)

end Thin
