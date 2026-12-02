import Bisection16

namespace Design16.Bisection
open Finset

theorem moment_sum {V : Type*} [DecidableEq V] (blocks : Finset (Finset V))
    (part : Finset V) (t lam : Nat)
    (inc : ∀ q : Finset V, q.card = t → (blocks.filter (fun b => q ⊆ b)).card = lam) :
    ∑ b ∈ blocks, (b ∩ part).card.choose t = part.card.choose t * lam := by
  classical
  have within (b : Finset V) :
      (b ∩ part).powersetCard t = (part.powersetCard t).filter (fun q => q ⊆ b) := by
    ext q
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_inter_iff]
    tauto
  calc
    _ = ∑ b ∈ blocks, ∑ q ∈ part.powersetCard t, (if q ⊆ b then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.card_powersetCard, within]
      simp
    _ = ∑ q ∈ part.powersetCard t, ∑ b ∈ blocks, (if q ⊆ b then 1 else 0 : ℕ) :=
      Finset.sum_comm
    _ = ∑ _q ∈ part.powersetCard t, lam := by
      apply Finset.sum_congr rfl
      intro q hq
      simpa using inc q (Finset.mem_powersetCard.mp hq).2
    _ = _ := by simp


def hist (D : Family) (A : Points) (i : Nat) := (D.filter (fun B => (B ∩ A).card = i)).card

theorem localMoment (D : Family) (hd : Design D) (A : Points) {t : Nat} (ht : t ≤ 3) :
    ∑ i ∈ range 8, hist D A i * i.choose t = A.card.choose t * multiplicity t := by
  classical
  have mem (B : Points) (hB : B ∈ D) : (B ∩ A).card ∈ range 8 := by
    have e := card_le_card (inter_subset_left (s₁:=B) (s₂:=A))
    have h7 := hd.1 B hB
    exact Finset.mem_range.mpr (by omega)
  have fib := sum_fiberwise_of_maps_to' (s:=D) (t:=range 8)
    (g:=fun B => (B ∩ A).card) mem (fun i => i.choose t)
  rw [← moment_sum D A t (multiplicity t) (fun Q hQ => by
    have e := lower D hd Q (by omega)
    simpa [through,hQ] using e)]
  simpa [hist] using fib

theorem side_bound (D : Family) (hd : Design D) (A : Points) (hA : A.card = 8) :
    hist D A 0 + hist D A 7 ≤ 4 := by
  have e0 := localMoment D hd A (t:=0) (by decide)
  have e1 := localMoment D hd A (t:=1) (by decide)
  have e2 := localMoment D hd A (t:=2) (by decide)
  have e3 := localMoment D hd A (t:=3) (by decide)
  simp [Finset.sum_range_succ, hA, multiplicity,Nat.choose] at e0 e1 e2 e3
  omega

#print axioms side_bound
end Design16.Bisection
