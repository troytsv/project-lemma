module

public import Deletion019.Missing
public import Deletion019.RowSound

@[expose] public section

namespace Score27Pilot.E
open Finset Modular019 Score27
variable {K : Type} [Field K] [DecidableEq K] {x y : K}

theorem Saturated.no_third (H : Saturated x y) {j : ℕ} (hj : j<36)
    (ha : 3 ≠ j) (hb : 10 ≠ j) (he : val x y 3 = val x y j) : False := by
  have hd := (H.collision (by decide) (by decide) (by decide) (forced₁ x y)).2
  have hh := H.in_fiber hj (H.no_diag hj (by decide) ha.symm he.symm) he.symm
  rw [hd,mem_insert,mem_singleton] at hh
  rcases hh with h|h
  · exact ha (H.pair_inj (by decide) hj h.symm)
  · exact hb (H.pair_inj (by decide) hj h.symm)

theorem Saturated.no_bad (H : Saturated x y) (p : ℕ) [CharP K p]
    (hp : p=0 ∨ 29 ≤ p) {r : W}
    (hz : evalK K r x y = 0) (h : bad r = true) : False := by
  have transfer (i j : ℕ) (hs : same r (row i j) = true) : val x y i = val x y j :=
    (row_zero x y i j).mp (same_zero p hp hs hz)
  simp only [bad,Bool.or_eq_true] at h
  rcases h with (((hc|hi)|h₁)|h₂)|h₃
  · exact const_nonzero p hp hc hz
  · obtain ⟨t,ht,hs⟩ := List.any_eq_true.mp hi
    have hcheck := List.all_eq_true.mp covers.1 _ ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨hlt,hlt'⟩,hd⟩ := hcheck
    have he := (H.collision (hlt.trans hlt') hlt' hlt.ne (transfer _ _ hs)).1
    rw [he] at hd
    contradiction
  · exact H.no_third (by decide : 17 < 36) (by decide) (by decide) (transfer _ _ h₁)
  · exact H.no_third (by decide : 32 < 36) (by decide) (by decide) (transfer _ _ h₂)
  · rw [Bool.and_eq_true] at h₃
    exact H.no_four (transfer _ _ h₃.1) (transfer _ _ h₃.2)

theorem Saturated.line (H : Saturated x y) (p : ℕ) [CharP K p]
    (hp : p=0 ∨ 29 ≤ p) (v : ℕ) (hv : v=5 ∨ v=1) (lines : List W)
    (hc : allRows v lines = true) :
    ∃ r ∈ lines, evalK K r x y = 0 := by
  obtain ⟨i,j,hval,h⟩ := H.use_coverage v hv lines hc
  have hz := (row_zero _ _ _ _).mpr hval
  obtain ⟨r,hr,hs⟩ := List.any_eq_true.mp (h.resolve_right (H.no_bad p hp hz))
  exact ⟨r,hr,same_zero p hp hs hz⟩

theorem Saturated.roots (H : Saturated x y) (p : ℕ) [CharP K p] (hp : p=0 ∨ 29 ≤ p) :
    (∃ r ∈ first, evalK K r x y = 0) ∧ (∃ s ∈ second, evalK K s x y = 0) :=
  ⟨H.line p hp 5 (.inl rfl) first covers.2.2.2.1,
   H.line p hp 1 (.inr rfl) second covers.2.2.2.2.1⟩

theorem Saturated.member (H : Saturated x y) (p : ℕ) [CharP K p] (hp : p=0 ∨ 29 ≤ p) :
    ∃ xs ∈ candidates, ∃ t d : K, d ≠ 0 ∧
      points K xs = (shape x y).image (fun w => t+d*w) := by
  obtain ⟨⟨_,hr,er⟩,_,hs,es⟩ := H.roots p hp
  exact affine K p hp x y hr hs er es

theorem chart_deletion (p : ℕ) [CharP K p] (hp : p=0 ∨ p.Prime ∧ 29 ≤ p)
    (x y : K) (A : Finset K) (ha : A={0,1,-4,x,x+2,y}) (hc : A.card = 6)
    (hf : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c=2*b → a=b)
    (hs : ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ 27) :
    ∃ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image (fun q => 2*q.1-q.2)).card ≤ 21 := by
  by_contra! hn
  subst A
  have H : Saturated x y := ⟨hc,hf,hs,hn⟩
  obtain ⟨_,hx,_,_,hd,he⟩ := H.member p (hp.imp_right And.right)
  obtain ⟨z,hz,hsmall⟩ := pullback p hp H.card H.free H.small hx hd he
  exact (hn z hz).not_ge hsmall

#print axioms Saturated.roots
#print axioms Saturated.member
#print axioms chart_deletion
end Score27Pilot.E
