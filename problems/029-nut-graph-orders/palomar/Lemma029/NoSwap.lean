module

public import Lemma029.Grid

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc


open Nut19

/-- Change variables in the real adjacency sum. -/
theorem kernelSymmetry {W : Type} [Fintype W] {G : SimpleGraph W} (f : G ≃g G)
    {z : W → ℝ} (ket : InAdjKernel G z) : InAdjKernel G (fun x => z (f x)) := by
  intro x
  apply Eq.trans _ (ket (f x))
  apply Fintype.sum_equiv f.toEquiv
  intro y
  simp only [show f.toEquiv y = f y from rfl,f.map_rel_iff]

theorem actsByScalar {W : Type} [Fintype W] {G : SimpleGraph W} (h : IsNut G)
    (f : G ≃g G) {z : W → ℝ} (ket : InAdjKernel G z) (nz : ∀ x, z x ≠ 0) :
    ∃ c : ℝ, ∀ x, z (f x) = c*z x := by
  obtain ⟨⟨w⟩,u,_,span⟩ := h
  obtain ⟨a,ha⟩ := (span z).mp ket
  obtain ⟨b,hb⟩ := (span _).mp (kernelSymmetry f ket)
  have ne : a≠0 := fun e => nz w (by rw [ha,e,zero_mul])
  refine ⟨b/a,fun x => ?_⟩
  rw [hb x,ha x,← mul_assoc,div_mul_cancel₀ _ ne]

section Fibres

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

/-- When the two signs of a nut vector distinguish the classes, inequivalent
    numbers of opposite neighbourhoods exclude every possible exchange. -/
theorem noExchange [Nonempty Y] (G : SimpleGraph ((I × X) ⊕ (J × Y))) (h : IsNut G)
    (z : ((I × X) ⊕ (J × Y)) → ℝ) (ker : InAdjKernel G z)
    (lt : ∀ u, z (.inl u) < 0) (gt : ∀ v, 0 < z (.inr v))
    (small : Fintype.card I < Fintype.card J)
    (fibres : ∀ i a b v, G.Adj (.inl (i,a)) (.inr v) ↔ G.Adj (.inl (i,b)) (.inr v))
    (separates : ∀ p q a b, (∀ u, G.Adj (.inl u) (.inr (p,a)) ↔ G.Adj (.inl u) (.inr (q,b))) → p=q)
    (f : G ≃g G) (x) : sideOf (f x) = sideOf x := by
  obtain ⟨c,sc⟩ := actsByScalar h f ker (by rintro (u|v); exact (lt u).ne; exact (gt v).ne')
  by_cases pos : 0<c
  · have e := sc x
    rcases x with u|v <;> cases p : f _ <;> rw [p] at e
    · rfl
    · exact ((mul_neg_of_pos_of_neg pos (lt u)).not_ge ((gt _).le.trans_eq e)).elim
    · exact ((mul_pos pos (gt v)).not_ge (e.symm.trans_le (lt _).le)).elim
    · rfl
  have non := le_of_not_gt pos
  have L (u : I × X) : ∃ v, f (.inl u) = .inr v := by
    cases e : f (.inl u) with
    | inr v => exact ⟨v,rfl⟩
    | inl i =>
      have g := sc (.inl u)
      rw [e] at g
      exact ((lt i).not_ge ((mul_nonneg_of_nonpos_of_nonpos non (lt u).le).trans_eq g.symm)).elim
  obtain ⟨y⟩ := ‹Nonempty Y›
  have D (p : J) : ∃ i, f (.inr (p,y)) = .inl i := by
    cases e : f (.inr (p,y)) with
    | inl i => exact ⟨i,rfl⟩
    | inr v =>
      have g := sc (.inr (p,y))
      rw [e] at g
      exact ((gt v).not_ge (g.trans_le (mul_nonpos_of_nonpos_of_nonneg non (gt _).le))).elim
  choose k hk using D
  have inj : Function.Injective (fun p => (k p).1) := by
    intro p q same
    apply separates p q y y
    intro u
    obtain ⟨v,hv⟩ := L u
    rw [G.adj_comm (v:=.inr (p,y)),G.adj_comm (v:=.inr (q,y)),← f.map_rel_iff,
        ← f.map_rel_iff (a:=.inr (q,y)) (b:=.inl u),hk,hk,hv]
    change (k p).1 = (k q).1 at same
    exact (fibres (k p).1 (k p).2 (k q).2 v).trans (by rw [same])
  exact (small.not_ge (Fintype.card_le_of_injective _ inj)).elim

end Fibres

end NutInc
