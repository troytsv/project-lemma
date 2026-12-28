module

public import Lemma040.Stack
public import Lemma040.Pad

@[expose] public section

namespace Heavy.Global
open Finset
set_option autoImplicit false

/-- P designates the rows to be priced. A also includes the zero-weight
ambient rows. There is no upper bound on the number of fours of A. -/
structure Ambient (F : List Nat) (A P : Family) : Prop where
  sub : P ⊆ A
  points : ∀ S ∈ A, S ⊆ range 16
  pair : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty
  cap : (fours P).card ≤ 10
  chosen : fam F ⊆ fours P
  many : 7 ≤ (fours A).card

theorem fewer_fours {P T : Family} (sub : P ⊆ T) : fours P ⊆ fours T := by
  intro S h
  obtain ⟨mem,sz⟩ := in_fours.mp h
  exact in_fours.mpr ⟨sub mem,sz⟩

theorem fewer_prices {B P T : Family} (sub : P ⊆ T) (h : Priced B T) : Priced B P := by
  obtain ⟨a,d,ell,h⟩ := h
  refine ⟨a,d,ell,h.pos,h.strict,h.top,fun S mem => h.large S (sub mem),?_⟩
  have debt : fours P \ B ⊆ fours T \ B := by
    intro S mem
    obtain ⟨first,last⟩ := mem_sdiff.mp mem
    exact mem_sdiff.mpr ⟨fewer_fours sub first,last⟩
  have credit := h.credit
  rw [← sum_sdiff debt] at credit
  exact le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) credit

/-- The exact exits are small. The eight-row exit is an inclusion. -/
theorem ambient_pattern {A T : Family} {allow : Kind → Prop} (sub : T ⊆ A)
    (many : 7 ≤ (fours A).card) (full : fours T = fours A ∨ 8 ≤ (fours T).card)
    (h : Pattern allow T) :
    Pattern (fun k => allow k ∧ k ≠ .six1 ∧ k ≠ .six2 ∧
      (k ≠ .eight → (fours A).card = 7)) A := by
  obtain ⟨k,e,yes,fix,inside,exactly⟩ := h
  have size (ne : k ≠ .eight) : fours T = fours A ∧
      (fours A).card = 7 ∧ 7 ≤ k.model.length := by
    have inj : Function.Injective (fun S : Finset Nat => S.image e) := image_injective e.injective
    have bound : (fours T).card ≤ k.model.length := by
      have eq : (send e (fours T)).card = (fours T).card := card_image_of_injective _ inj
      rw [← eq,exactly ne,fam]
      simpa only [List.length_map] using List.toFinset_card_le (k.model.map Column.cells)
    have limit : k.model.length ≤ 7 := by
      cases k <;> first | decide | contradiction
    have same := full.resolve_right (by omega)
    rw [same] at bound
    exact ⟨same,by omega,by omega⟩
  refine ⟨k,e,⟨yes,?_,?_,fun ne => (size ne).2.1⟩,fix,
    Subset.trans inside (send_mono e (fewer_fours sub)),?_⟩
  · intro eq
    subst k
    have bad := (size (by intro h; cases h)).2.2
    exact Nat.not_le_of_gt (by decide : Kind.six1.model.length < 7) bad
  · intro eq
    subst k
    have bad := (size (by intro h; cases h)).2.2
    exact Nat.not_le_of_gt (by decide : Kind.six2.model.length < 7) bad
  · intro ne
    rw [← (size ne).1]
    exact exactly ne

/-- The integer quote concerns P itself. A structural alternative concerns
all ambient fours, even when only the six root rows have positive weights. -/
theorem padded {F : List Nat} {pages : List (List Op)} {A P : Family} {allow : Kind → Prop}
    (ok : Checked F pages) (tag : Tagged allow pages.flatten) (occ : Ambient F A P) :
    Priced (fam F) P ∨
    Pattern (fun k => allow k ∧ k ≠ .six1 ∧ k ≠ .six2 ∧
      (k ≠ .eight → (fours A).card = 7)) A := by
  obtain ⟨T,lo,hi,_,cap,full⟩ := pad occ.sub occ.cap
  have good : Eligible F T :=
    ⟨fun S h => occ.points S (hi h),fun S h U t => occ.pair S (hi h) U (hi t),
      cap,Subset.trans occ.chosen (fewer_fours lo)⟩
  rcases classify ok tag good with charge | pattern
  · exact Or.inl (fewer_prices lo charge)
  · exact Or.inr (ambient_pattern hi occ.many full pattern)

end Heavy.Global
