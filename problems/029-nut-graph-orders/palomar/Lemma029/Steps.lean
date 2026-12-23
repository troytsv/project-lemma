module

public import Lemma029.Prime

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

variable {A : Type} [Field A] [DecidableEq A] {S : Finset A}

theorem torusRow [Fintype A] (f : A → ℝ) (i : A) :
    row (torus S) f i = ∑ a ∈ S, f (a+i) := by
  rw [row]
  trans ∑ j, if j-i ∈ S then f j else 0
  · apply sum_congr rfl
    intro j _; by_cases h : j-i ∈ S <;> simp [torus,h]
  rw [← sum_filter]
  symm
  apply sum_bij (fun a _ => a+i)
  · intro a h; simpa using h
  · intro _ _ _ _ h; exact add_right_cancel h
  · intro b m; exact ⟨b-i,(mem_filter.mp m).2,sub_add_cancel _ _⟩
  · intro _ _; rfl

def affine (i a : A) (h : a≠0) : Equiv.Perm A where
  toFun j := a*j+i
  invFun j := (j-i)/a
  left_inv j := by simp [h]
  right_inv j := by dsimp only; rw [mul_div_cancel₀ _ h,sub_add_cancel]

theorem torusAffine (z : 0 ∉ S) (cl : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) (i : A) {a : A}
    (m : a ∈ S) : preserves (torus S) (affine i a (ne_of_mem_of_not_mem m z)) := by
  have nz := ne_of_mem_of_not_mem m z
  let e : A ↪ A := ⟨(a*·),fun _ _ h => mul_left_cancel₀ nz h⟩
  have perm : S.map e = S := by
    apply eq_of_subset_of_card_le _ (by rw [card_map])
    intro y my
    obtain ⟨b,bm,rfl⟩ := mem_map.mp my
    exact cl _ m b bm
  intro x y
  change a*y+i-(a*x+i) ∈ S ↔ y-x ∈ S
  rw [add_sub_add_right_eq_sub,← mul_sub]
  change e (y-x) ∈ S ↔ y-x ∈ S
  exact (congrArg (fun T : Finset A => e (y-x) ∈ T) perm.symm).to_iff.trans (by simp)

theorem fieldGood [Fintype A] {p : ℕ} [Fact p.Prime] [CharP A p]
    (a : 0 < S.card) (b : (S.card : ZMod p) ≠ 0) (z : 0 ∉ S)
    (neg : ∀ x ∈ S, -x ∈ S) (cl : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) :
    Good (torus S) S.card := by
  refine ⟨?_,by positivity,?_,?_,fieldInj S b⟩
  · intro i j e
    change i-j ∈ S; rw [← neg_sub]; exact neg _ e
  · intro i j k l e g
    let u := affine i (j-i) (ne_of_mem_of_not_mem e z)
    let v := affine k (l-k) (ne_of_mem_of_not_mem g z)
    have hu : preserves (torus S) u := torusAffine z cl i e
    have hv : preserves (torus S) v := torusAffine z cl k g
    refine ⟨u.symm.trans v,?_,?_,?_⟩
    · intro x y; rw [Equiv.trans_apply,Equiv.trans_apply,hv _ _]
      simpa only [Equiv.apply_symm_apply] using (hu (u.symm x) (u.symm y)).symm
    · have x : u.symm i = 0 := u.symm_apply_eq.mpr (by simp [u,affine])
      rw [Equiv.trans_apply,x]; simp [v,affine]
    · have x : u.symm j = 1 := u.symm_apply_eq.mpr (by simp [u,affine])
      rw [Equiv.trans_apply,x]; simp [v,affine]
  · intro i; rw [torusRow]; simp

theorem stepGood {p : ℕ} [Fact p.Prime] {T : Finset (ZMod p)}
    (a : 0 < T.card) (b : T.card < p) (z : 0 ∉ T)
    (neg : ∀ x ∈ T, -x ∈ T) (cl : ∀ x ∈ T, ∀ y ∈ T, x*y ∈ T) :
    Good (torus T) T.card := by
  refine fieldGood (p:=p) a ?_ z neg cl
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact fun e => b.not_ge (Nat.le_of_dvd a e)

end NutInc
