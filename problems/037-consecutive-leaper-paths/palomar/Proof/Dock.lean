module

public import Proof.Reflect
public import Proof.Insert

@[expose] public section

namespace Thin
open Site

def shift (t : Nat) (x : Point) : Point := (x.1,x.2+t)
def lm (r a k : Nat) := draw r a (atLayer a k 0)
def le (r a k : Nat) := draw r a (aux k r)
def rm (r a k : Nat) := draw r a (atLayer a k (4*r+1))
def re (r a k : Nat) := draw r a (aux k (3*r+1))

def Boundary (r a : Nat) (x y : Point) :=
  x.2=0 ∧ y.2=r ∧ Band r x ∧ ¬ Band r y ∧ family r x=a

variable {r a k b n : Nat} {A B : Trace Point} {x y : Point} {c : Bool}

theorem left_boundary (ha : a<2) (hk : k<r) : Boundary r a (lm r a k) (le r a k) := by
  have h : Band r (lm r a k) := by simp only [Band,lm,draw,atLayer]; omega
  refine ⟨rfl,rfl,h,?_,?_⟩
  · simp only [Band,le,draw]
    split <;> omega
  unfold Band at h
  rw [family,ite_eq_left h]
  simp only [lm,atLayer,draw]
  omega

/-- Recovering the layer from a real edge uses the exterior row. -/
theorem identify (e : Jump r x y) (bd : Boundary r a x y) (hy : OnBoard r n y) :
    ∃ k, k<r ∧ x=lm r a k ∧ y=le r a k := by
  obtain ⟨z,t,h,g,p⟩ := bd
  unfold Band at h g
  rw [family,ite_eq_left h] at p
  unfold Jump Direct at e
  unfold OnBoard at hy
  by_cases u : y.1<r
  · refine ⟨y.1,u,Prod.ext ?_ z,Prod.ext ?_ t⟩
    · simp only [lm,atLayer,draw]; omega
    simp only [le,draw]
    split <;> omega
  refine ⟨y.1-(2*r+1),by omega,Prod.ext ?_ z,Prod.ext ?_ t⟩
  · simp only [lm,atLayer,draw]; omega
  simp only [le,draw]
  split <;> omega

theorem face_old_mark (r a k : Nat) :
    Jump r (shift (4*r+2) (lm r a k)) (re r a k) := by
  simp only [Jump,Direct,lm,atLayer,re,shift,draw]
  split <;> omega

theorem face_old_aux (r a k : Nat) :
    Jump r (shift (4*r+2) (le r a k)) (rm r a k) := by
  simp only [Jump,Direct,le,atLayer,rm,shift,draw]
  split <;> omega

structure Panel (r a k : Nat) (A : Trace Point) : Prop where
  size : A.n = (r+1)*(4*r+2)
  inside : ∀ ⦃z⦄, A.Has z → OnBoard r (4*r+2) z
  same : ∀ ⦃z⦄, A.Has z → family r z = a
  full : ∀ z, OnBoard r (4*r+2) z → Band r z → family r z = a → A.Has z
  jump : ∀ ⦃z w⦄, A.Edge z w → Jump r z w
  left : A.Edge (lm r a k) (le r a k)
  right : A.Edge (rm r a k) (re r a k)

theorem panel (hr : 3 ≤ r) (ha : a<2) (hk : k<r) : ∃ A, Panel r a k A := by
  obtain ⟨T,M⟩ := choose_layer hr ha hk
  have inj : ∀ ⦃u v⦄, T.Has u → T.Has v → draw r a u = draw r a v → u = v := by
    intro u v hu hv e
    exact (draw_label (M.strip.inside hu)).symm.trans
      ((congrArg (label r) e).trans (draw_label (M.strip.inside hv)))
  refine ⟨T.map _ inj,⟨M.size,?_,?_,?_,?_,Trace.map_edge M.ports.left,Trace.map_edge M.ports.right⟩⟩
  · intro z t
    obtain ⟨u,hu,rfl⟩ := Trace.map_has.1 t
    exact draw_inside (M.strip.inside hu)
  · intro z t
    obtain ⟨u,hu,rfl⟩ := Trace.map_has.1 t
    exact draw_family ha (M.strip.inside hu)
  · intro z hz h c
    unfold Band at h
    rw [family,ite_eq_left h] at c
    exact Trace.map_has.2 ⟨mark (z.1-r) z.2,M.strip.covers _ _ (by omega) (Nat.zero_le _) hz.2
      (by omega),by simp only [draw,Nat.add_sub_of_le h.1]⟩
  rintro _ _ ⟨i,j,hi,hj,d,rfl,rfl⟩
  have q : T.Edge (T.f i) (T.f j) := ⟨i,j,hi,hj,d,rfl,rfl⟩
  exact draw_jump (M.strip.inside q.left) (M.strip.inside q.right) (M.strip.legal q)

theorem panel_add (hr : 3 ≤ r) (P : Panel r a k B)
    (ok : A.Valid c (Jump r)) (dis : A.Apart B)
    (e : A.Bond c (shift (4*r+2) (lm r a k)) (shift (4*r+2) (le r a k))) :
    ∃ C, Trace.Added c (Jump r) A B C (shift (4*r+2) (lm r a k))
         (shift (4*r+2) (le r a k)) (re r a k) (rm r a k) ∧
         C.Step (lm r a k) (le r a k) := by
  obtain ⟨C,S⟩ := Trace.attach jump_symm ok P.jump dis e P.right.symm
    (face_old_mark r a k) (face_old_aux r a k)
  refine ⟨C,S,S.inner P.left ?_⟩
  rintro (⟨h,_⟩|⟨h,_⟩)
  · have : 0=3*r+1 := congrArg Prod.snd h
    omega
  have : 0=4*r+1 := congrArg Prod.snd h
  omega

end Thin
