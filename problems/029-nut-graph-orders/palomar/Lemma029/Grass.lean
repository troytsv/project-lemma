module

public import Lemma029.Family
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Lines

open Module Submodule

abbrev F := ZMod 2
abbrev U := Fin 5 → F
abbrev P := {x : U // x ≠ 0}
abbrev L := {l : Submodule F U // finrank F l = 2}

instance : Fintype L := by
  have : _root_.Finite L := Finite.of_injective (fun l : L => (l.val : Set U))
    (fun _ _ e => Subtype.ext (SetLike.coe_injective e))
  exact Fintype.ofFinite _

def far : Rel L := fun l m => Disjoint l.val m.val

theorem cardP : Fintype.card P = 31 := by
  rw [show Fintype.card P = _ from Fintype.card_subtype_compl (· = (0:U)),
      Fintype.card_subtype_eq]
  simp [U,F,ZMod.card]

theorem cardLine (l : L) : Fintype.card {i : P // i.val ∈ l.val} = 3 := by
  let e : {i : P // i.val ∈ l.val} ≃ {x : l.val // x ≠ 0} :=
    ⟨fun i => ⟨⟨i.val.val,i.prop⟩,fun h => i.val.prop (congrArg Subtype.val h)⟩,
     fun x => ⟨⟨x.val.val,fun h => x.prop (Subtype.ext h)⟩,x.val.prop⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_subtype_compl (· = (0:l.val)),
      Fintype.card_subtype_eq, Module.card_eq_pow_finrank (K:=F),l.prop,ZMod.card]
  rfl

set_option maxHeartbeats 650000 in
theorem two (x y : P) (ne : x ≠ y) : ∃! l : L, x.val ∈ l.val ∧ y.val ∈ l.val := by
  let f := (LinearMap.toSpanSingleton F U x.val).coprod (LinearMap.toSpanSingleton F U y.val)
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨a,b⟩ h
    have bit : ∀ c : F, c = 0 ∨ c = 1 := by decide
    rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;>
      simp [f,x.prop,y.prop] at h ⊢
    have yy : y.val + y.val = 0 := by
      funext i
      change y.val i + y.val i = (0 : F)
      exact (show ∀ z : F, z + z = 0 by decide) _
    exact ne (Subtype.ext (add_right_cancel (h.trans yy.symm)))
  have rk : finrank F (LinearMap.range f) = 2 := by
    rw [← (LinearEquiv.ofInjective f inj).finrank_eq,Module.finrank_prod]
    simp
  refine ⟨⟨_,rk⟩,⟨⟨(1,0),by simp [f]⟩,⟨(0,1),by simp [f]⟩⟩,?_⟩
  rintro l ⟨u,v⟩
  refine Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_ (rk.trans l.prop.symm)).symm
  rintro _ ⟨⟨a,b⟩,rfl⟩
  exact l.val.add_mem (l.val.smul_mem a u) (l.val.smul_mem b v)

theorem far_iff (l m : L) : far l m ↔ ¬∃ i : P, i.val ∈ l.val ∧ i.val ∈ m.val := by
  rw [far,Submodule.disjoint_def]
  constructor
  · rintro h ⟨i,u,v⟩
    exact i.prop (h _ u v)
  · intro h x u v
    by_contra e
    exact h ⟨⟨x,e⟩,u,v⟩

end Lines
end NutInc
