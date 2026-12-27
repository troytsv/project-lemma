module

public import Proof.Colour

@[expose] public section

namespace Thin
open Zebra

/-- Two finite lists suffice, one for each family. -/
def TwoLists (r n : ℕ) :=
  ∀ a : ℕ, a<2 → ∃ m, ∃ f : Fin m → Cell (3*r+1) n, ColourLoop r n a f

/-- The chosen ordered jump starts just before the split. The length
    of the first piece is determined by the color of that jump's tail. -/
def Force (r n : ℕ) :=
  ∀ x y : Cell (3*r+1) n, Middle x → Middle y → Leap r x y →
    ∃ f : Fin (2*(r+1)*n) → Cell (3*r+1) n, IsPath (Leap r) f ∧
      ∃ i j, i.val+1 = portion r n (tone x) ∧ j.val=i.val+1 ∧ f i=x ∧ f j=y

variable {r n m t : ℕ} {x y : Cell (3*r+1) n}

theorem place_of_jump (hr : 3≤r) (hn : 0<n)
    {f : Fin m → Cell (3*r+1) n} (p : IsPath (Leap r) f) (size : m=2*(r+1)*n)
    (i j : Fin m) (g : j.val=i.val+1) (u : Middle (f i)) (v : Middle (f j)) :
    i.val+1 = portion r n (tone (f i)) := by
  obtain ⟨k,_,e,_,h,_⟩ := split_lengths hr hn p size
  have a : turn i=j := Fin.ext ((turn_val _ (by omega)).trans g.symm)
  have b := (e i).mp ⟨u,a.symm ▸ v⟩
  rw [b,h]

theorem force_tiles (hr : 3≤r) (q : ℕ) (hq : 0<q) (eq : n=(4*r+2)*q) : Force r n := by
  have hn : 0<n := by have := repeat_wide r q hq; omega
  intro x y u v e
  obtain ⟨f,p,i,j,_,g,rfl,rfl⟩ := prescribed hr q hq eq x y u v e
  exact ⟨f,p,i,j,place_of_jump hr hn p rfl i j g u v,g,rfl,rfl⟩

theorem TwoLists.grow (L : TwoLists r n) (hr : 3≤r) (q : ℕ) (eq : t=(4*r+2)*q)
    {a b : ℕ} (ha : a<2) (hb : b<2) (ne : a≠b) :
    ∃ P Q, Front r (n+t) a P ∧ Front r (n+t) b Q ∧ P.n+Q.n=2*(r+1)*(n+t) := by
  subst t
  obtain ⟨m,f,F⟩ := L a ha
  obtain ⟨l,g,G⟩ := L b hb
  have lengths := F.sum G ha hb ne
  obtain ⟨X,s,h⟩ := F.front
  obtain ⟨Y,u,d⟩ := G.front
  obtain ⟨P,p,e⟩ := s.grow hr ha q
  obtain ⟨Q,y,i⟩ := u.grow hr hb q
  refine ⟨P,Q,p,y,?_⟩
  rw [e,i,h,d,Nat.mul_add _ n,Nat.mul_assoc 2 (r+1) ((4*r+2)*q)]
  omega

/-- Both cycles grow before the prescribed cut is made. In particular
    the cut can cross a new seam. -/
theorem TwoLists.force (L : TwoLists r n) (hr : 3≤r) (hn : 0<n)
    (q : ℕ) (eq : t=(4*r+2)*q) : Force r (n+t) := by
  intro x y u v e
  let X := coords x
  let Y := coords y
  have ne : family r X≠family r Y := family_ne u v e
  obtain ⟨P,Q,F,G,sz⟩ := L.grow hr q eq (family_lt r X) (family_lt r Y) ne
  obtain ⟨A,D,d,ix,jy⟩ := bridge F.loop G.loop (F.apart G ne)
    (F.full X (bounded x) u rfl) (G.full Y (bounded y) v rfl) e
  obtain ⟨f,p,w⟩ := read_trail D (d.trans sz).symm
  have l := P.pos
  have h := Q.pos
  let i : Fin (2*(r+1)*(n+t)) := ⟨P.n-1,by omega⟩
  let j : Fin (2*(r+1)*(n+t)) := ⟨P.n,by omega⟩
  have a : f i=x := coords_inj ((w i).trans ix)
  have b : f j=y := coords_inj ((w j).trans jy)
  have jump : j.val=i.val+1 := by dsimp [i,j]; omega
  refine ⟨f,p,i,j,?_,jump,a,b⟩
  rw [← a]
  exact place_of_jump hr (by omega) p rfl i j jump (a.symm ▸ u) (b.symm ▸ v)

theorem Force.openAt (H : Force r n) (hn : r+1<n) :
    OpenAt r (3*r+1) n (2*(r+1)*n) := by
  let x : Cell (3*r+1) n := (⟨r,by omega⟩,⟨0,by omega⟩)
  let y : Cell (3*r+1) n := (⟨2*r,by omega⟩,⟨r+1,hn⟩)
  obtain ⟨f,h,_⟩ := H x y (by dsimp [Middle,x]; omega) (by dsimp [Middle,y]; omega)
    (by simp only [Leap,Gap,x,y]; omega)
  exact ⟨f,h⟩

end Thin
