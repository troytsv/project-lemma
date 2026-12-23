module

public import Lemma029.BundleMoves
public import Lemma029.Separation

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Bundle

open Link
variable {A B : Type} [Field A] [Field B] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

/-- Affine maps can move any directed step to any other one while permuting the columns. -/
theorem directed (S : Finset (A × B)) (nz : ∀ z ∈ S, z ∈ Shift.both A B)
    (cl : ∀ z ∈ S, ∀ w ∈ S, z*w ∈ S)
    {x y : A × B} (h : allowed S x y) :
    ∃ e p, preserves (allowed S) e ∧ lifts e p ∧ e 0 = x ∧ e 1 = y := by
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
  refine ⟨e,affine x.1 u.1 t.1,?_,fun _ => rfl,by simp [ev],by simp [ev,u]⟩
  intro i j
  rw [allowed,allowed,ev,ev,add_sub_add_right_eq_sub,← mul_sub]
  change g.toEmbedding (j-i) ∈ S ↔ j-i ∈ S
  exact (congrArg (fun T : Finset (A × B) => g.toEmbedding (j-i) ∈ T) eq.symm).to_iff.trans (by simp)

theorem build (S : Finset (A × B)) (nz : ∀ z ∈ S, z ∈ Shift.both A B)
    (cl : ∀ z ∈ S, ∀ w ∈ S, z*w ∈ S) (good : Good (allowed S) S.card)
    (all : ∀ a : A, a ≠ 0 → ∃ b, (a,b) ∈ S) :
    Blocks (allowed S) S.card := by
  refine ⟨good,?_,?_,?_,?_⟩
  · intro x h
    have e := nz _ h
    simp [Shift.both] at e
  · intro x y z w h k
    obtain ⟨f,p,hf,hp,rfl,rfl⟩ := directed S nz cl h
    obtain ⟨g,q,hg,hq,rfl,rfl⟩ := directed S nz cl k
    refine ⟨f.symm.trans g,p.symm.trans q,?_,?_,by simp,by simp⟩
    · intro i j
      rw [Equiv.trans_apply,Equiv.trans_apply,hg]
      simpa only [Equiv.apply_symm_apply] using (hf (f.symm i) (f.symm j)).symm
    · intro i
      rw [Equiv.trans_apply,Equiv.trans_apply,hq]
      apply congrArg q
      apply p.injective
      rw [← hp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · intro i a b
    refine ⟨Equiv.addRight (0,b-a),?_,?_,?_⟩
    · intro x y
      simp only [allowed,Equiv.coe_addRight,add_sub_add_right_eq_sub]
    · intro x; simp [Equiv.coe_addRight]
    · simp
  · intro i a j ne
    obtain ⟨b,m⟩ := all (j-i) (sub_ne_zero.mpr ne.symm)
    exact ⟨b+a,by simpa only [allowed,Prod.mk_sub_mk,add_sub_cancel_right] using m⟩

omit [Fintype B] in
theorem half {u v : ℕ} {X : Finset A} {Y : Finset B}
    (a : Part X u) (b : Part Y v) (o : Odd u) (t : Odd v) (ne : (-1:A) ≠ 1)
    (count : 2*u = Fintype.card A-1) :
    ∀ z : A, z ≠ 0 → ∃ w, (z,w) ∈ Link.join X Y := by
  have disj : Disjoint X (X.image Neg.neg) := by
    apply disjoint_left.mpr
    intro i h m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    have g := a.exp _ h
    rw [o.neg_pow,a.exp _ hx] at g
    exact ne g
  have eq : X ∪ X.image Neg.neg = univ.erase 0 := by
    apply eq_of_subset_of_card_le
    · intro z h
      rw [mem_erase]
      refine ⟨?_,mem_univ _⟩
      rcases mem_union.mp h with h|h
      · exact a.unit z h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact neg_ne_zero.mpr (a.unit _ hx)
    · rw [card_union_of_disjoint disj,card_image_of_injective _ neg_injective,
        a.card,← two_mul,count,card_erase_of_mem (mem_univ _),card_univ]
  intro z hz
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < Y.card by rw [b.card];exact t.pos)
  have m : z ∈ X ∪ X.image Neg.neg := by rw [eq]; simp [hz]
  rcases mem_union.mp m with h|h
  · exact ⟨w,joined.mpr (.inl (mem_product.mpr ⟨h,hw⟩))⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact ⟨-w,joined.mpr (.inr (by simp [hx,hw]))⟩
end Bundle

end NutInc
