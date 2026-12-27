module

public import Uniform

@[expose] public section
namespace Thin.Square
open Zebra Finset

variable {r m : ℕ} {f : Fin m → Sq r} {c : Bool}

theorem mandatory (hr : 3≤r) (p : IsPath (Leap r) f)
    (z : c=true → Closes (Leap r) f) (tight : m=limitAt r c)
    (v : Sq r) (u : rim v) (o : r%2=0 → shade v=1) :
    ∃ i, interior c i ∧ f i=v := by
  have h : 5≤m := tight.symm ▸ nontrivial hr c
  unfold limitAt at tight
  split at tight
  · rename_i ho
    have a : (used c f anySite).card+quota c 2=m := size_used f c h
    have d := oddCapacity hr ho
    have e := covered_count r
    exact (charge h p z (odd_rule hr ho)).2 (by omega) v ((mem_select v).mpr u)
  rename_i even
  have e : r%2=0 := by omega
  have d := evenCapacity hr e
  have a := (steps_count h p z).1
  obtain ⟨b,y⟩ := charge h p z (even_rule hr e)
  simp only [card_empty,Nat.add_zero] at b y
  exact y (by omega) v ((mem_select v).mpr ⟨u,o e⟩)

theorem forced_ends (hr : 3≤r) (p : IsPath (Leap r) f) (eq : m=pathLength r (3*r+1))
    (i : Fin m) (endAt : i.val=0 ∨ i.val+1=m) :
    ¬mid r (f i).1 ∧ ¬mid r (f i).2 ∧ (r%2=0 → shade (f i)=1) := by
  obtain ⟨a,b⟩ := (cap (c:=false) hr p (by simp)).2 (eq.trans (square_values hr).1) rfl i endAt
  exact ⟨fun h => a (.inl h),fun h => a (.inr h),b⟩

def starts (r a m : ℕ) :=
  ∃ f : Fin m → Sq r, IsPath (Leap r) f ∧ ∃ i, i.val=0 ∧ shade (f i)=a

theorem start_even (hr : 3≤r) (he : r%2=0) :
    attainedMax (starts r 0) (pathLength r (3*r+1)-1) := by
  let k := pathLength r (3*r+1)
  have eq := (uniform hr (le_refl (3*r+1))).1.1
  have positive : 5≤k := by rw [show k=limitAt r false from (square_values hr).1]; exact nontrivial hr _
  constructor
  · obtain ⟨f,h⟩ := eq.1
    let g (i : Fin (k-1)) : Fin k := ⟨i.val+1,by omega⟩
    have inj : Function.Injective g := by
      intro i j u
      have a := congrArg Fin.val u
      simp only [g] at a
      exact Fin.ext (by omega)
    let b : Fin (k-1) := ⟨0,by omega⟩
    let a : Fin k := ⟨0,by omega⟩
    have s := (forced_ends hr h rfl a (.inl rfl)).2.2 he
    have d := shade_flip _ _ (h.2 a (g b) rfl)
    refine ⟨f ∘ g,⟨h.1.comp inj,?_⟩,b,rfl,show shade (f (g b))=0 by omega⟩
    intro i j u
    exact h.2 _ _ (by simp only [g];omega)
  rintro n ⟨f,h,i,b,w⟩
  have l := eq.2 n ⟨f,h⟩
  have ne : n ≠ pathLength r (3*r+1) :=
    fun a => by have := (forced_ends hr h a i (.inl b)).2.2 he; omega
  omega

end Thin.Square
