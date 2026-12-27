module

public import Lemma038.FourShape

@[expose] public section

/-! A row x links i to j when the occurrence x+i has a partner in column j. -/
namespace AbelianFour
variable {G : Type*} [AddCommGroup G]

def OneOut (S T : Finset G) : Prop :=
  ∀ x ∈ S, ∀ i ∈ T, ∃! j, j ∈ T ∧ j ≠ i ∧ x+(i-j) ∈ S

def NoFork (S T : Finset G) : Prop :=
  ∀ x ∈ S, ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T,
    j ≠ i → k ≠ i → x+(j-i) ∈ S → x+(k-i) ∈ S → j = k

structure Four (T : Finset G) (a b c d : G) : Prop where
  ha : a ∈ T
  hb : b ∈ T
  hc : c ∈ T
  hd : d ∈ T
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  cases : ∀ j ∈ T, j = a ∨ j = b ∨ j = c ∨ j = d

variable {T : Finset G} {a b c d : G}

omit [AddCommGroup G] in
theorem Four.rot (h : Four T a b c d) : Four T b c d a :=
  ⟨h.hb,h.hc,h.hd,h.ha,h.bc,h.bd,h.ab.symm,h.cd,h.ac.symm,h.ad.symm,
    fun j hj => by have := h.cases j hj; tauto⟩

omit [AddCommGroup G] in
theorem Four.swap (h : Four T a b c d) : Four T a c b d :=
  ⟨h.ha,h.hc,h.hb,h.hd,h.ac,h.ab,h.ad,h.bc.symm,h.cd,h.bd,
    fun j hj => by have := h.cases j hj; tauto⟩

omit [AddCommGroup G] in
theorem four_extend (n : T.card = 4) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ∃ d, Four T a b c d := by
  classical
  have len : ({a,b,c} : Finset G).card = 3 :=
    Finset.card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
  obtain ⟨d, hd, h⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b,c} : Finset G).card < T.card by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  have sz : ({d,a,b,c} : Finset G).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simpa using h : d ∉ ({a,b,c} : Finset G)), len]
  have sub : ({d,a,b,c} : Finset G) ⊆ T := by simp [Finset.insert_subset_iff,hd,ha,hb,hc]
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨d,ha,hb,hc,hd,ab,ac,Ne.symm h.1,bc,Ne.symm h.2.1,Ne.symm h.2.2,?_⟩
  intro i hi
  rw [← eq] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  tauto

end AbelianFour
