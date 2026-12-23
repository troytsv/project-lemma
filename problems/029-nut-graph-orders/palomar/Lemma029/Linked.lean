module

public import Lemma029.Spread

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Link

variable {A B : Type} [Field A] [Field B] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

def allowed (S : Finset (A × B)) : Rel (A × B) := fun x y => y-x ∈ S

omit [DecidableEq A] [DecidableEq B] in
theorem valence (S : Finset (A × B)) (x : A × B) :
    row (allowed S) (fun _ => 1) x = S.card := by
  have e : (univ.filter (fun y => allowed S x y)) = S.map (Equiv.addRight x).toEmbedding := by
    ext y
    rw [mem_filter]
    simp only [mem_univ,true_and,mem_map,Equiv.toEmbedding_apply,
      Equiv.coe_addRight,allowed]
    exact ⟨fun h => ⟨y-x,h,sub_add_cancel y x⟩,fun ⟨z,h,g⟩ => by rw [← g,add_sub_cancel_right]; exact h⟩
  simp only [row,← sum_filter,e,sum_const,card_map,nsmul_eq_mul,mul_one]

private theorem frame (S : Finset (A × B)) (nz : ∀ z ∈ S, z ∈ Shift.both A B)
    (cl : ∀ z ∈ S, ∀ w ∈ S, z*w ∈ S)
    {x y : A × B} (h : allowed S x y) :
    ∃ e : Equiv.Perm (A × B), preserves (allowed S) e ∧ e 0 = x ∧ e 1 = y := by
  let u := y-x
  have t := nz u h
  simp only [Shift.both,mem_product,mem_erase,mem_univ,and_true] at t
  have inj : Function.Injective (u*·) :=
    fun _ _ a => Prod.ext (mul_left_cancel₀ t.1 (congrArg Prod.fst a))
      (mul_left_cancel₀ t.2 (congrArg Prod.snd a))
  let g := Equiv.ofBijective (u*·) ⟨inj,Finite.surjective_of_injective inj⟩
  let e := g.trans (Equiv.addRight x)
  have ev (w : A × B) : e w = u*w+x := rfl
  have eq : S.map g.toEmbedding = S := by
    apply eq_of_subset_of_card_le _ (by rw [card_map])
    intro k m
    obtain ⟨l,lm,rfl⟩ := mem_map.mp m
    exact cl u h _ lm
  refine ⟨e,?_,by simp [ev],by simp [ev,u]⟩
  intro i j
  rw [allowed,allowed,ev,ev,add_sub_add_right_eq_sub,← mul_sub]
  change g.toEmbedding (j-i) ∈ S ↔ j-i ∈ S
  exact (congrArg (fun T : Finset (A × B) => g.toEmbedding (j-i) ∈ T) eq.symm).to_iff.trans (by simp)

theorem linkedGood (S : Finset (A × B)) (pos : 0 < S.card)
    (nz : ∀ z ∈ S, z ∈ Shift.both A B) (neg : ∀ z ∈ S, -z ∈ S)
    (cl : ∀ z ∈ S, ∀ w ∈ S, z*w ∈ S) (full : faithful (allowed S)) :
    Good (allowed S) S.card := by
  refine ⟨?_,by positivity,?_,valence S,full⟩
  · intro x y e
    change x-y ∈ S; rw [← neg_sub]; exact neg _ e
  · intro i j k l e f
    obtain ⟨g,h,rfl,rfl⟩ := frame S nz cl e
    obtain ⟨v,t,rfl,rfl⟩ := frame S nz cl f
    refine ⟨g.symm.trans v,?_,by simp,by simp⟩
    intro x y
    rw [Equiv.trans_apply,Equiv.trans_apply,t]
    simpa only [Equiv.apply_symm_apply] using (h (g.symm x) (g.symm y)).symm

end Link

end NutInc
