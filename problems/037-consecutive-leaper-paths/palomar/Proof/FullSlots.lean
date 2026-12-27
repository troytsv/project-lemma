module

public import Proof.Path
public import Proof.Tickets
public import Proof.HallBox
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace Thin.Loss
open Fold

/-- Two signs per interior mark, with four additional specified incidences. -/
def slots (r : Int) (c : Bool × Bool → Dot × Bool) (p : Dot) (s : Bool) :=
  rect 0 2 (r+1) (r-2) p ∨ ∃ i, c i = (p,s)

private theorem slotCount (r : Int) (h : 3 ≤ r) :
    (r+1).toNat * (r-2).toNat * 2 + 2*2 = r.toNat * (r-1).toNat * 2 := by
  rw [show (r+1).toNat = (r-2).toNat + 3 by omega,
      show r.toNat = (r-2).toNat + 2 by omega,
      show (r-1).toNat = (r-2).toNat + 1 by omega]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- A chosen hit preserves the sign. Equality of two signed targets
    therefore recovers the source mark even when the target labels repeat. -/
theorem fullSlots (r : Int) (f g : Dot → Int) (c : Bool × Bool → Dot × Bool)
    (h : 3 ≤ r) (ci : Function.Injective c)
    (dis : ∀ i, ¬ rect 0 2 (r+1) (r-2) (c i).1)
    (inj : ∀ p s q t, slots r c p s → slots r c q t → f p = f q → p = q)
    (hit : ∀ p s, slots r c p s →
      ∃ q, rect 0 2 r (r-1) q ∧ 0 < g q ∧ g q = f p + signed s) :
    ∀ q, rect 0 2 r (r-1) q → ∀ s,
      ∃ p, slots r c p s ∧ 0 < g q ∧ g q = f p + signed s := by
  let Y := {p : Dot // rect 0 2 (r+1) (r-2) p}
  let X := {q : Dot // rect 0 2 r (r-1) q}
  let : Fintype Y := rectFintype 0 2 (r+1) (r-2)
  let : Fintype X := rectFintype 0 2 r (r-1)
  let S := (Y × Bool) ⊕ (Bool × Bool)
  let addr : S → Dot × Bool := Sum.elim (fun a : Y × Bool => (a.1.val,a.2)) c
  have mem (i : S) : slots r c (addr i).1 (addr i).2 := by
    cases i with
    | inl a => exact .inl a.1.property
    | inr j => exact .inr ⟨j,rfl⟩
  have distinct : Function.Injective addr := by
    intro i j e
    cases i with
    | inl a =>
      cases j with
      | inl b =>
        have eq : a.1 = b.1 := Subtype.ext (congrArg Prod.fst e)
        have st : a.2 = b.2 := congrArg (fun z : Dot × Bool => z.2) e
        exact congrArg Sum.inl (Prod.ext eq st)
      | inr k =>
        have eq : a.1.val = (c k).1 := congrArg Prod.fst e
        exact False.elim (dis k (eq ▸ a.1.property))
    | inr k =>
      cases j with
      | inl b =>
        have eq : (c k).1 = b.1.val := congrArg Prod.fst e
        exact False.elim (dis k (eq.symm ▸ b.1.property))
      | inr l => exact congrArg Sum.inr (ci e)
  have witness (i : S) : ∃ q, rect 0 2 r (r-1) q ∧ 0 < g q ∧
      g q = f (addr i).1 + signed (addr i).2 := hit _ _ (mem i)
  choose q legal pos value using witness
  let pick (i : S) : X × Bool := (⟨q i,legal i⟩,(addr i).2)
  have unique : Function.Injective pick := by
    intro i j e
    have same : q i = q j := congrArg (fun a : X × Bool => a.1.val) e
    have sign : (addr i).2 = (addr j).2 := congrArg (fun z : X × Bool => z.2) e
    apply distinct
    refine Prod.ext (inj _ _ _ _ (mem i) (mem j) ?_) sign
    have eq := value i
    rw [same, sign, value j] at eq
    omega
  have size : Fintype.card S = Fintype.card (X × Bool) := by
    have ycard : Fintype.card Y = (r+1).toNat * (r-2).toNat :=
      rectCard 0 2 (r+1) (r-2)
    have xcard : Fintype.card X = r.toNat * (r-1).toNat := rectCard 0 2 r (r-1)
    simp only [S, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, ycard, xcard]
    exact slotCount r h
  have onto := ((Fintype.bijective_iff_injective_and_card pick).mpr ⟨unique,size⟩).2
  intro x hx s
  obtain ⟨i,e⟩ := onto (⟨x,hx⟩,s)
  have same : q i = x := congrArg (fun a : X × Bool => a.1.val) e
  have sign : (addr i).2 = s := congrArg Prod.snd e
  rw [← same, ← sign]
  exact ⟨(addr i).1, mem i, pos i, value i⟩

end Thin.Loss
