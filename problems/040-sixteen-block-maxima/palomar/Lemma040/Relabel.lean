module

public import Lemma040.Setup

@[expose] public section

namespace Heavy.Global
open Column Finset
set_option autoImplicit false

theorem back (e : Equiv.Perm Nat) (S : Finset Nat) :
    (S.image e).image e.symm = S := by
  rw [image_image,e.symm_comp_self,image_id]

theorem unfix (e : Equiv.Perm Nat) (same : fixes e) : fixes e.symm := by
  intro i hi
  exact e.symm_apply_eq.mpr (same i hi).symm

theorem immobile (e : Equiv.Perm Nat) (same : fixes e) : (range 16).image e = range 16 := by
  have act : ∀ (g : Equiv.Perm Nat), fixes g → ∀ i ∈ range 16, g i ∈ range 16 := by
    intro g fixed i hi
    apply mem_range.mpr
    by_contra ge
    have eq := g.injective (fixed (g i) (Nat.le_of_not_lt ge))
    rw [eq] at ge
    exact ge (mem_range.mp hi)
  ext i
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact act e same j hj
  · intro h
    exact mem_image.mpr ⟨e.symm i,act _ (unfix e same) i h,e.apply_symm_apply _⟩

theorem undo (e : Equiv.Perm Nat) (P : Family) : send e.symm (send e P) = P := by
  have h : (fun S : Finset Nat => (S.image e).image e.symm) = id := funext (back e)
  rw [send,send,image_image,Function.comp_def,h,image_id]

theorem permute_fours (e : Equiv.Perm Nat) (P : Family) :
    fours (send e P) = send e (fours P) := by
  unfold send fours
  rw [filter_image]
  simp only [card_image_of_injective _ e.injective]

theorem stable_eligible {F : List Nat} {P : Family} (good : Eligible F P)
    (e : Equiv.Perm Nat) (same : fixes e) (hold : send e (fam F) = fam F) :
    Eligible F (send e P) := by
  constructor
  · intro T hT
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
    exact immobile e same ▸ (image_mono (f := ⇑e) (good.sub S hS))
  · intro S hs T ht
    obtain ⟨A,a,rfl⟩ := mem_image.mp hs
    obtain ⟨B,b,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi⟩ := good.pair A a B b
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    exact ⟨e i, mem_inter.mpr ⟨mem_image_of_mem e ha,mem_image_of_mem e hb⟩⟩
  · have inject : Function.Injective (fun S : Finset Nat => S.image e) := image_injective e.injective
    rw [permute_fours,send,card_image_of_injective _ inject]
    exact good.cap
  · rw [permute_fours,← hold]
    exact image_mono (fun S => S.image e) good.chosen

theorem value_image (e : Equiv.Perm Nat) (a : Nat → Nat) (S : Finset Nat) :
    total a (S.image e) = total (a ∘ e) S := by
  rw [total,sum_image e.injective.injOn]
  rfl

/-- Pull the integer prices back as well as the supports. In particular, the
six labels are a set here, with no choice of a new heaviest prefix. -/
theorem pull_price (e : Equiv.Perm Nat) (same : fixes e) {B P : Family}
    (proof : Priced (send e B) (send e P)) : Priced B P := by
  obtain ⟨a,d,ell,h⟩ := proof
  refine ⟨a ∘ e,d,ell,h.pos,?_,?_,?_,?_⟩
  · rw [← value_image,immobile e same]
    exact h.strict
  · intro S hs
    rw [← value_image]
    exact h.top _ (mem_image_of_mem _ hs)
  · intro S hs sz
    rw [← value_image]
    apply h.large _ (mem_image_of_mem _ hs)
    rwa [card_image_of_injective _ e.injective]
  · have inj : Function.Injective (fun S : Finset Nat => S.image e) := image_injective e.injective
    have totalCredit := h.credit
    rw [permute_fours,send,send,← image_sdiff _ _ inj,
        sum_image inj.injOn,sum_image inj.injOn] at totalCredit
    simpa only [value_image] using totalCredit

theorem send_twice (e g : Equiv.Perm Nat) (P : Family) :
    send g (send e P) = send (e.trans g) P := by
  unfold send
  rw [image_image]
  apply image_congr
  intro S _
  rw [Function.comp_apply,image_image]
  rfl

theorem pull_pattern {allow : Kind → Prop} (e : Equiv.Perm Nat) (same : fixes e)
    {P : Family} (pat : Pattern allow (send e P)) : Pattern allow P := by
  obtain ⟨k,g,y,h,sub,all⟩ := pat
  rw [permute_fours,send_twice] at sub all
  refine ⟨k,e.trans g,y,?_,sub,all⟩
  intro i hi
  rw [Equiv.trans_apply,same i hi,h i hi]

end Heavy.Global
