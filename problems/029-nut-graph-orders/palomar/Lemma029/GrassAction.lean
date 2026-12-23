module

public import Lemma029.Grass

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Lines

open Module Submodule

abbrev moved (g : U ≃ₗ[F] U) (l : L) : L :=
  ⟨l.val.map (g : U →ₗ[F] U),
   ((l.val.equivMapOfInjective g.toLinearMap g.injective).finrank_eq.symm.trans l.prop)⟩

theorem moved_mem (g : U ≃ₗ[F] U) (l : L) (x : U) :
    x ∈ (moved g l).val ↔ g.symm x ∈ l.val := mem_map_equiv l.val

def perm (g : U ≃ₗ[F] U) : Equiv.Perm L where
  toFun := moved g
  invFun := moved g.symm
  left_inv l := by
    apply Subtype.ext
    ext x
    rw [moved_mem,moved_mem,LinearEquiv.symm_symm,LinearEquiv.symm_apply_apply]
  right_inv l := by
    apply Subtype.ext
    ext x
    rw [moved_mem,moved_mem,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]

theorem pres (g : U ≃ₗ[F] U) : preserves far (perm g) := by
  intro l m
  change far (moved g l) (moved g m) ↔ _
  rw [far,far,Submodule.disjoint_def,Submodule.disjoint_def]
  constructor
  · intro h x a b
    have e : g x = 0 := h (g x) (by rwa [moved_mem,LinearEquiv.symm_apply_apply])
      (by rwa [moved_mem,LinearEquiv.symm_apply_apply])
    exact g.injective (e.trans (map_zero g).symm)
  · intro h x a b
    have e := h (g.symm x) ((moved_mem g l _).mp a) ((moved_mem g m _).mp b)
    exact g.symm.injective (e.trans (map_zero g.symm).symm)

theorem move_eq (g : U ≃ₗ[F] U) (l m : L)
    (h : ∀ x : l.val, g x.val ∈ m.val) : perm g l = m := by
  change moved g l = m
  apply Subtype.ext
  apply Submodule.eq_of_le_of_finrank_eq _ ((moved g l).prop.trans m.prop.symm)
  rintro _ ⟨x,hx,rfl⟩
  exact h ⟨x,hx⟩

def join (l m : L) := l.val.subtype.coprod m.val.subtype

theorem inj {l m : L} (h : far l m) : Function.Injective (join l m) := by
  rw [← LinearMap.ker_eq_bot,join,LinearMap.ker_coprod_of_disjoint_range]
  · simp
  · rw [range_subtype,range_subtype]; exact h

set_option maxHeartbeats 600000 in
theorem act : arcs far := by
  intro l m a b h k
  let u : l.val ≃ₗ[F] a.val := LinearEquiv.ofFinrankEq _ _ (l.prop.trans a.prop.symm)
  let v : m.val ≃ₗ[F] b.val := LinearEquiv.ofFinrankEq _ _ (m.prop.trans b.prop.symm)
  let f := LinearEquiv.ofInjective (join l m) (inj h)
  let t := LinearEquiv.ofInjective (join a b) (inj k)
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq
    (f.symm.trans ((u.prodCongr v).trans t))
  have w (x : l.val) (y : m.val) : (u x).val + (v y).val = g (x.val + y.val) := by
    have z := hg (f (x,y))
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at z
    exact z
  refine ⟨perm g,pres g,move_eq g l a ?_,move_eq g m b ?_⟩
  · intro x
    have z := w x 0
    simp only [map_zero,Submodule.coe_zero,add_zero] at z
    rw [← z]; exact (u x).prop
  · intro y
    have z := w 0 y
    simp only [map_zero,Submodule.coe_zero,zero_add] at z
    rw [← z]; exact (v y).prop

end Lines
end NutInc
