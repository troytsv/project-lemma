/-
Distinctness is by visited sets. Neither a reversal nor a rotation of the
same tour can be counted twice. Open paths have both endpoints fixed.
-/
module

public import Recode

@[expose] public section
namespace Thin
open Square Finset Zebra

def realizes {r m : ℕ} (c : Bool) (S : Finset (Sq r)) (f : Fin m → Sq r) :=
  IsPath (Leap r) f ∧ (c=true → Closes (Leap r) f) ∧
  (c=false → ∀ i : Fin m,
    (i.val=0 → coords (f i)=(3*r,if r%2=0 then 2*r+1 else r-1)) ∧
    (i.val+1=m → coords (f i)=(2*r+1,3*r))) ∧ univ.image f=S

def many (r : ℕ) (c : Bool) (m : ℕ) :=
  ∃ U : Finset (Finset (Sq r)), U.card=2^(r*r) ∧
    ∀ S∈U, ∃ f : Fin m → Sq r, realizes c S f

namespace Gem
open ThinWrap

variable {r m : ℕ}

private theorem label_a (hr : 3≤r) :
    toPoint (tipA r)=(3*r,if r%2=0 then 2*r+1 else r-1) := by
  simp only [toPoint,tipA,Prod.mk.injEq]
  split_ifs <;> omega

private theorem label_b (r : ℕ) : toPoint (tipB r)=(2*r+1,3*r) := by
  simp only [toPoint,tipB,Prod.mk.injEq];omega

private theorem visible {T : Trace V} (w : Route r T)
    {f : Fin m → Sq r} (l : T.n=m)
    (read : ∀ i, coords (f i)=toPoint (T.f i.val))
    (x : V) (ok : within r x) :
    T.Has x ↔ toPoint x ∈ (univ.image f).image coords := by
  constructor
  · rintro ⟨i,b,rfl⟩
    let j : Fin m := ⟨i,by omega⟩
    exact mem_image.mpr ⟨_,mem_image.mpr ⟨j,mem_univ _,rfl⟩,read j⟩
  intro h
  obtain ⟨p,a,b⟩ := mem_image.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  rw [read] at b
  have d : i.val<T.n := by omega
  have g := w.1 (p:=T.f i.val) ⟨i.val,d,rfl⟩
  unfold within at g ok
  simp only [toPoint,Prod.mk.injEq] at b
  exact ⟨i.val,d,Prod.ext (by omega) (by omega)⟩

theorem encode (hr : 3≤r) (c : Bool) (A : Finset (Keys r)) :
    ∃ S : Finset (Sq r), (∃ f : Fin (limitAt r c) → Sq r, realizes c S f) ∧
      ∀ j, toPoint (spare r (choice j)) ∈ S.image coords ↔ j∈A := by
  obtain ⟨T,w,h,z,q,bits⟩ := display hr c A
  obtain ⟨f,p,cl,eq,read⟩ := exact_read hr w h z
  refine ⟨univ.image f,⟨f,p,cl,?_,rfl⟩,?_⟩
  · intro e i
    obtain ⟨a,b⟩ := q e
    constructor
    · intro g
      rw [read,g]
      exact (congrArg toPoint a).trans (label_a hr)
    intro g
    rw [read,show i.val=T.n-1 by omega]
    exact (congrArg toPoint b).trans (label_b r)
  intro j
  have grow : 3≤(r:Int) := by omega
  have v := (spare_ok grow (index_ok grow (below_key j)).1).1
  exact (visible w eq read _ v).symm.trans (bits j)

theorem family (hr : 3≤r) (c : Bool) : many r c (limitAt r c) := by
  choose F h k using encode hr c
  have inj : Function.Injective F := by
    intro A B d
    ext j
    rw [←k A,←k B,d]
  refine ⟨(univ : Finset (Keys r)).powerset.image F,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_powerset,card_univ,Fintype.card_prod,Fintype.card_fin]
  intro S g
  obtain ⟨A,_,rfl⟩ := mem_image.mp g
  exact h A

end Gem

theorem many_squares {r : ℕ} (hr : 3≤r) :
    many r false (pathLength r (3*r+1)) ∧ many r true (cycleLength r (3*r+1)) := by
  rw [(square_values hr).1,(square_values hr).2]
  exact ⟨Gem.family hr false,Gem.family hr true⟩

end Thin
