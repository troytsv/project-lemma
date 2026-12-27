module

public import Proof.Tile

@[expose] public section

namespace Thin

abbrev Point := Nat × Nat
def OnBoard (r n : Nat) (z : Point) : Prop := z.1 < 3*r+1 ∧ z.2 < n

def Direct (r i j x y : Nat) : Prop :=
  ((i+r = j ∨ j+r = i) ∧ (x+(r+1)=y ∨ y+(r+1)=x)) ∨
  ((i+(r+1) = j ∨ j+(r+1) = i) ∧ (x+r=y ∨ y+r=x))

def Jump (r : Nat) (z w : Point) : Prop := Direct r z.1 w.1 z.2 w.2

theorem jump_symm {r : Nat} : ∀ ⦃x y⦄, Jump r x y → Jump r y x := by
  intro x y h
  unfold Jump Direct at *
  omega

open Site

def draw (r a : Nat) : Site → Point
  | mark i x => (r+i,x)
  | aux k y => (if (k+y+r+a+1)%2=0 then k else k+2*r+1,y)

def label (r : Nat) (z : Point) : Site :=
  if z.1 < r then aux z.1 z.2
  else if z.1 ≤ 2*r then mark (z.1-r) z.2
  else aux (z.1-(2*r+1)) z.2

def Band (r : Nat) (x : Point) := r ≤ x.1 ∧ x.1 ≤ 2*r

def family (r : Nat) (z : Point) : Nat :=
  if r ≤ z.1 ∧ z.1 ≤ 2*r then (z.1+z.2+r)%2 else (z.1+z.2+r+1)%2

variable {r a n : Nat} {u v : Site} {x y : Point}

theorem draw_inside (h : Fits a 0 n r u) : OnBoard r n (draw r a u) := by
  cases u <;> simp only [Fits,OnBoard,draw] at h ⊢
  · omega
  split <;> omega

theorem draw_label (h : Fits a 0 n r u) : label r (draw r a u) = u := by
  cases u with
  | mark i x =>
    simp only [Fits] at h
    simp only [label,draw,ite_eq_right (show ¬r+i<r by omega),
      ite_eq_left (show r+i≤2*r by omega),Nat.add_sub_cancel_left]
  | aux k y =>
    simp only [Fits] at h
    simp only [label,draw]
    split
    · rw [ite_eq_left (by omega)]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),show k+2*r+1-(2*r+1)=k by omega]

theorem draw_family (ha : a < 2) (h : Fits a 0 n r u) : family r (draw r a u) = a := by
  cases u with
  | mark i x =>
    have t : Band r (draw r a (mark i x)) := by
      simp only [Fits,Band,draw] at h ⊢
      omega
    unfold Band at t
    rw [family,ite_eq_left t]
    simp only [Fits,draw] at h ⊢
    omega
  | aux k y =>
    have t : ¬ Band r (draw r a (aux k y)) := by
      simp only [Fits,Band,draw] at h ⊢
      split <;> omega
    unfold Band at t
    rw [family,ite_eq_right t]
    simp only [Fits,draw] at h ⊢
    split <;> omega

theorem family_lt (r : Nat) (x : Point) : family r x < 2 := by
  unfold family
  split <;> omega

theorem family_ne (hx : Band r x) (hy : Band r y) (j : Jump r x y) :
    family r x ≠ family r y := by
  unfold Band at hx hy
  unfold Jump Direct at j
  rw [family,ite_eq_left hx,family,ite_eq_left hy]
  omega

theorem mark_jump {i k s t : Nat} (par : (i+s)%2 = a)
    (near : Near r (mark i s) (aux k t)) :
    Jump r (draw r a (mark i s)) (draw r a (aux k t)) := by
  simp only [Near,Reach] at near
  simp only [Jump,Direct,draw]
  split <;> omega

theorem draw_jump (hu : Fits a 0 n r u) (hv : Fits a 0 n r v)
    (near : Near r u v) : Jump r (draw r a u) (draw r a v) := by
  cases u <;> cases v
  · exact False.elim near
  · exact mark_jump hu.2.2.2 near
  · exact jump_symm (mark_jump hv.2.2.2 (near_symm near))
  exact False.elim near

namespace Trace

variable {V W : Type} {A : Trace V} {x y : V}

def map (A : Trace V) (f : V → W) (inj : ∀ ⦃u v⦄, A.Has u → A.Has v → f u = f v → u = v) :
    Trace W where
  n := A.n
  f i := f (A.f i)
  pos := A.pos
  unique i j hi hj e := A.unique hi hj (inj ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ e)

variable {f : V → W} {inj : ∀ ⦃u v⦄, A.Has u → A.Has v → f u = f v → u = v}

theorem map_has {z : W} : (A.map f inj).Has z ↔ ∃ x, A.Has x ∧ f x = z := by
  constructor
  · rintro ⟨i,h,e⟩
    exact ⟨_,⟨i,h,rfl⟩,e⟩
  rintro ⟨x,⟨i,h,rfl⟩,e⟩
  exact ⟨i,h,e⟩

theorem map_edge (e : A.Edge x y) : (A.map f inj).Edge (f x) (f y) := by
  obtain ⟨i,j,hi,hj,d,rfl,rfl⟩ := e
  exact ⟨i,j,hi,hj,d,rfl,rfl⟩

theorem map_link {z : V} (e : A.Link x z y) : (A.map f inj).Link (f x) (f z) (f y) :=
  ⟨map_edge e.1,map_edge e.2.1,fun eq => e.2.2 (inj e.1.left e.2.1.left eq)⟩

end Trace

/-- A single cycle of actual, distinct squares. Both extreme cuts are
    expressed in board coordinates, with the auxiliary named existentially. -/
structure FamilyCycle (r n a : Nat) (P : Trace Point) : Prop where
  size : P.n = (r+1)*n
  inside : ∀ ⦃z⦄, P.Has z → OnBoard r n z
  same : ∀ ⦃z⦄, P.Has z → family r z = a
  full : ∀ z, OnBoard r n z → Band r z → family r z = a → P.Has z
  jump : ∀ ⦃z w⦄, P.Edge z w → Jump r z w
  upper : a = 0 → ∃ y, P.Link (r,0) y (r,2*r)
  lower : a = 1 → ∃ y, P.Link (2*r,r+1) y (2*r,3*r+1)

theorem realize {A : Trace Site} (ha : a < 2) (M : Run r a n A) :
    ∃ P, FamilyCycle r n a P := by
  have inj : ∀ ⦃u v⦄, A.Has u → A.Has v → draw r a u = draw r a v → u = v := by
    intro u v hu hv e
    exact (draw_label (M.strip.inside hu)).symm.trans
      ((congrArg (label r) e).trans (draw_label (M.strip.inside hv)))
  let P := A.map (draw r a) inj
  refine ⟨P,⟨M.size,?_,?_,?_,?_,?_,?_⟩⟩
  · intro z t
    obtain ⟨u,hu,rfl⟩ := Trace.map_has.1 t
    exact draw_inside (M.strip.inside hu)
  · intro z t
    obtain ⟨u,hu,rfl⟩ := Trace.map_has.1 t
    exact draw_family ha (M.strip.inside hu)
  · intro z hz h c
    unfold Band at h
    rw [family,ite_eq_left h] at c
    apply Trace.map_has.2
    refine ⟨mark (z.1-r) z.2,M.strip.covers _ _ (by omega) (Nat.zero_le _) hz.2 (by omega),?_⟩
    simp only [draw,Nat.add_sub_of_le h.1]
  · rintro _ _ ⟨i,j,hi,hj,d,rfl,rfl⟩
    have q : A.Edge (A.f i) (A.f j) := ⟨i,j,hi,hj,d,rfl,rfl⟩
    exact draw_jump (M.strip.inside q.left) (M.strip.inside q.right) (M.strip.legal q)
  · intro h
    have q := Trace.map_link (inj:=inj) (M.upper h)
    simp only [draw,Nat.zero_add,Nat.add_zero] at q
    exact ⟨_,q⟩
  intro h
  have q := Trace.map_link (inj:=inj) (M.lower h)
  simp only [draw,show r+r=2*r by omega,show r+1+2*r=3*r+1 by omega] at q
  exact ⟨_,q⟩

theorem families (hr : 3 ≤ r) (ha : a < 2) (q : Nat) (hq : 0 < q) :
    ∃ P, FamilyCycle r ((4*r+2)*q) a P := by
  obtain ⟨A,h⟩ := run hr ha q hq
  exact realize ha h

end Thin
