module

public import Lemma029.Family

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Rigid

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}

omit [Fintype A] [Fintype B] in
theorem third (hn : 5 ≤ n) (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  let z : Fin n := ⟨2,by omega⟩
  by_contra! h
  have a : x = i ∨ x=j := or_iff_not_imp_left.mpr (h x)
  have b : y = i ∨ y=j := or_iff_not_imp_left.mpr (h y)
  have c : z = i ∨ z=j := or_iff_not_imp_left.mpr (h z)
  simp only [x,y,z,Fin.ext_iff] at a b c
  omega

theorem separate (hn : 5 ≤ n) {i j : Fin n}
    (h : ∀ p : Pair n, i∈p.val ↔ j∈p.val) : i=j := by
  obtain ⟨k,a,b⟩ := third hn i j
  have m := (h (edge i k a.symm)).mp (by simp)
  exact ((inside a.symm j).mp m).resolve_right b.symm |>.symm

theorem commonNext (d : Rule) (hn : 5 ≤ n) {p q : Pair n} (h : touch p q) :
    ∃ u, d.link u p ∧ d.link u q := by
  obtain ⟨i,j,k,ij,ik,jk,rfl,rfl⟩ := incident h
  have m : 2 ≤ #((univ : Finset (Fin n)) \ {i,j,k}) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp [ij,ik,jk];omega
  cases d
  · refine ⟨edge j k jk,⟨?_,j,by simp,by simp⟩,⟨?_,k,by simp,by simp⟩⟩
    · intro e
      have u : k ∈ (edge j k jk).val := by simp
      rw [e] at u
      simp [ik.symm,jk.symm] at u
    · intro e
      have u : j ∈ (edge j k jk).val := by simp
      rw [e] at u
      simp [ij.symm,jk] at u
  · obtain ⟨s,sub,sz⟩ := exists_subset_card_eq m
    refine ⟨⟨s,sz⟩,?_,?_⟩
    · rintro ⟨l,t,u⟩
      have := (mem_sdiff.mp (sub t)).2
      rcases (inside ij l).mp u with rfl|rfl <;> simp at this
    · rintro ⟨l,t,u⟩
      have := (mem_sdiff.mp (sub t)).2
      rcases (inside ik l).mp u with rfl|rfl <;> simp at this

theorem viaTouch {T : Type} {f : Pair n → T} (e : ∀ p q, touch p q → f p = f q) :
    ∀ p q, f p = f q := by
  intro p q
  obtain ⟨i,j,a,rfl⟩ := shape p
  obtain ⟨k,l,b,rfl⟩ := shape q
  have hit : ∀ p q : Pair n, ∀ u, u ∈ p.val → u ∈ q.val → f p = f q := by
    intro r s u w z
    by_cases ne : r=s
    · rw [ne]
    exact e r s ⟨ne,u,w,z⟩
  by_cases same : i=k
  · exact hit _ _ i (by simp) (by simp [same])
  trans f (edge i k same)
  · exact hit _ _ i (by simp) (by simp)
  · exact hit _ _ k (by simp) (by simp)

/-- A nonsingular relation has no repeated columns. -/
theorem noTwins (g : faithful R) {a b : A} (h : ∀ x, R x a ↔ R x b) : a=b := by
  let δ (i j : A) : ℝ := if i=j then 1 else 0
  have atCol (x y : A) : row R (δ y) x = if R x y then 1 else 0 := by
    rw [row,sum_eq_single y]
    · simp [δ]
    · intro j _ ne; simp [δ,ne.symm]
    · simp
  have e (x : A) : row R (δ a) x = row R (δ b) x := by
    rw [atCol,atCol]; simp only [h x]
  by_contra ne
  have u := eqRow g e a
  simp [δ,Ne.symm ne] at u

theorem neighborEq (g : faithful R) (u v w : Equiv.Perm A)
    (e : ∀ a b, R (u a) (v b) ↔ R a b)
    (f : ∀ a b, R (u a) (w b) ↔ R a b) : v=w := by
  ext b
  apply noTwins g
  intro x
  obtain ⟨a,rfl⟩ := u.surjective x
  exact (e a b).trans (f a b).symm
end Rigid

end NutInc
