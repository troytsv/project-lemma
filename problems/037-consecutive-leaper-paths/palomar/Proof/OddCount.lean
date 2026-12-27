module

public import Proof.SquareNames

@[expose] public section
namespace Thin.Square
open Finset

private theorem splitCount {r : ℕ} (P A B : Sq r → Prop)
    (part : ∀ p, P p ↔ A p ∨ B p) (sep : ∀ p, A p → B p → False) :
    (select P).card = (select A).card + (select B).card := by
  have eq : select P = select A ∪ select B := by
    apply Finset.ext
    intro p
    rw [mem_select, mem_union, mem_select, mem_select]
    exact part p
  rw [eq]
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun {p} ha hb =>
    sep p ((mem_select p).mp ha) ((mem_select p).mp hb)

private theorem countMiddle (r : ℕ) :
    (select (r:=r) core).card = (r+1)*(r+1) := by
  let loc (p : Sq r) := (p.1.val-r, p.2.val-r)
  have eq : (select (r:=r) core).card =
      ((range (r+1)) ×ˢ (range (r+1))).card := by
    refine card_bij (fun p _ => loc p) ?_ ?_ ?_
    · intro p hp
      rw [mem_select] at hp
      unfold core mid at hp
      rw [mem_product, mem_range, mem_range]
      dsimp only [loc]
      omega
    · intro p hp q hq e
      rw [mem_select] at hp hq
      unfold core mid at hp hq
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      dsimp only [loc] at e₁ e₂
      apply Prod.ext <;> apply Fin.ext <;> omega
    · intro z hz
      rw [mem_product, mem_range, mem_range] at hz
      let p : Sq r := (⟨r+z.1, by omega⟩, ⟨r+z.2, by omega⟩)
      have hp : p ∈ select (r:=r) core := by
        rw [mem_select]
        dsimp only [p, core, mid]
        omega
      refine ⟨p, hp, ?_⟩
      apply Prod.ext <;> dsimp only [loc, p] <;> omega
  rw [eq, card_product, card_range]

-- Within each parity class the folded coordinates reflect about (r-1)/2.
private def mirrorCoord (r x : ℕ) := 2*r+2*((x-r)%2)-1-(x-r)

private theorem mirrorCoord_spec {r x : ℕ} (ho : r%2 = 1) (hx : mid r x) :
    mid r (mirrorCoord r x) ∧ mirrorCoord r (mirrorCoord r x) = x ∧
      fold r (mirrorCoord r x-r) + fold r (x-r) = r-1 := by
  unfold mid at hx
  have same : (mirrorCoord r x-r)%2 = (x-r)%2 := by
    unfold mirrorCoord
    omega
  have inside : mid r (mirrorCoord r x) := by
    unfold mid mirrorCoord
    omega
  refine ⟨inside, ?_, ?_⟩
  · change 2*r+2*((mirrorCoord r x-r)%2)-1-(mirrorCoord r x-r) = x
    rw [same]
    unfold mirrorCoord
    omega
  · unfold fold
    rw [same]
    split <;> unfold mirrorCoord <;> omega

private def mirrorCore {r : ℕ} (hr : 3 ≤ r) (p : Sq r) : Sq r :=
  (⟨mirrorCoord r p.1.val, by unfold mirrorCoord; omega⟩,
   ⟨mirrorCoord r p.2.val, by unfold mirrorCoord; omega⟩)

private theorem mirrorCore_spec {r : ℕ} (hr : 3 ≤ r) (ho : r%2 = 1)
    (p : Sq r) (hp : core p) :
    core (mirrorCore hr p) ∧ mirrorCore hr (mirrorCore hr p) = p ∧
      sum (mirrorCore hr p) + sum p = 2*(r-1) := by
  obtain ⟨x, xx, fx⟩ := mirrorCoord_spec ho hp.1
  obtain ⟨y, yy, fy⟩ := mirrorCoord_spec ho hp.2
  refine ⟨⟨x,y⟩, Prod.ext (Fin.ext xx) (Fin.ext yy), ?_⟩
  dsimp only [sum, mirrorCore]
  omega

private theorem countOpposite {r : ℕ} (hr : 3 ≤ r) (ho : r%2 = 1) :
    (high r).card = (select (r:=r) (fun p => core p ∧ sum p < r-1)).card := by
  unfold high
  refine card_bij' (fun p _ => mirrorCore hr p) (fun p _ => mirrorCore hr p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_select] at hp ⊢
    obtain ⟨inside, _, eq⟩ := mirrorCore_spec hr ho p hp.1
    exact ⟨inside, by omega⟩
  · intro p hp
    rw [mem_select] at hp ⊢
    obtain ⟨inside, _, eq⟩ := mirrorCore_spec hr ho p hp.1
    exact ⟨inside, by omega⟩
  · intro p hp
    rw [mem_select] at hp
    exact (mirrorCore_spec hr ho p hp.1).2.1
  · intro p hp
    rw [mem_select] at hp
    exact (mirrorCore_spec hr ho p hp.1).2.1

-- Fixing the second coordinate and first parity gives one point on the line.
private theorem linePoint {r : ℕ} (ho : r%2 = 1) (e y : ℕ) (he : e ≤ 1) (hy : y ≤ r) :
    ∃ x : ℕ, x ≤ r ∧ x%2 = e ∧ fold r x + fold r y = r-1 := by
  have bound : fold r y ≤ r-1 ∧ fold r y % 2 = 0 := by
    unfold fold
    split <;> omega
  by_cases even : e = 0
  · let x := r-1-fold r y
    have bit : x%2 = 0 := by unfold x; omega
    refine ⟨x, by unfold x; omega, by omega, ?_⟩
    have fx : fold r x = x := ite_eq_left bit
    rw [fx]
    unfold x
    omega
  · let x := 1+fold r y
    have bit : x%2 ≠ 0 := by unfold x; omega
    refine ⟨x, by unfold x; omega, by omega, ?_⟩
    have fx : fold r x = r-x := ite_eq_right bit
    rw [fx]
    unfold x
    omega

private theorem countLine {r : ℕ} (ho : r%2 = 1) (e : ℕ) (he : e ≤ 1) :
    (select (r:=r) (fun p => core p ∧ sum p = r-1 ∧ (p.1.val-r)%2 = e)).card = r+1 := by
  conv => rhs; rw [← card_range (r+1)]
  refine card_bij (fun p _ => p.2.val-r) ?_ ?_ ?_
  · intro p hp
    rw [mem_select] at hp
    have h := hp.1.2
    unfold mid at h
    rw [mem_range]
    omega
  · intro p hp q hq eq
    rw [mem_select] at hp hq
    obtain ⟨⟨px,py⟩,sp,ep⟩ := hp
    obtain ⟨⟨qx,qy⟩,sq,eq'⟩ := hq
    unfold mid at px py qx qy
    unfold sum at sp sq
    rw [eq] at sp
    have same : fold r (p.1.val-r) = fold r (q.1.val-r) := by omega
    unfold fold at same
    rw [ep, eq'] at same
    apply Prod.ext
    · apply Fin.ext
      split at same <;> omega
    · apply Fin.ext
      omega
  · intro y hy
    rw [mem_range] at hy
    obtain ⟨x, hx, ex, sx⟩ := linePoint ho e y he (by omega)
    refine ⟨(⟨r+x, by omega⟩, ⟨r+y, by omega⟩), ?_, ?_⟩
    · rw [mem_select]
      dsimp only [core, mid, sum]
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      exact ⟨by omega, sx, ex⟩
    · exact Nat.add_sub_cancel_left r y

theorem oddCapacity {r : ℕ} (hr : 3 ≤ r) (ho : r%2 = 1) :
    2*(high r).card + (seam r).card = r*(r+1) := by
  let H (p : Sq r) := core p ∧ r-1 < sum p
  let L (p : Sq r) := core p ∧ sum p < r-1
  let T (p : Sq r) := core p ∧ sum p = r-1
  let E (p : Sq r) := core p ∧ sum p = r-1 ∧ (p.1.val-r)%2 = 0
  let O (p : Sq r) := core p ∧ sum p = r-1 ∧ (p.1.val-r)%2 = 1
  let U (p : Sq r) := core p ∧ sum p ≤ r-1
  have all := splitCount (r:=r) core H U (by
    intro p
    constructor
    · intro hp
      by_cases h : r-1 < sum p
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, by omega⟩
    · exact fun h => h.elim (fun a => a.1) (fun b => b.1))
    (fun _ h u => Nat.not_lt_of_ge u.2 h.2)
  have rest := splitCount U L T (by
    intro p
    constructor
    · rintro ⟨hp, hs⟩
      by_cases h : sum p < r-1
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, hs⟩ | ⟨hp, hs⟩)
      · exact ⟨hp, Nat.le_of_lt hs⟩
      · exact ⟨hp, Nat.le_of_eq hs⟩)
    (fun _ l t => Nat.ne_of_lt l.2 t.2)
  have line := splitCount T E O (by
    intro p
    constructor
    · rintro ⟨hp, hs⟩
      by_cases h : (p.1.val-r)%2 = 0
      · exact Or.inl ⟨hp, hs, h⟩
      · exact Or.inr ⟨hp, hs, by omega⟩
    · rintro (⟨hp, hs, _⟩ | ⟨hp, hs, _⟩) <;> exact ⟨hp, hs⟩)
    (fun _ a b => Nat.zero_ne_one (a.2.2.symm.trans b.2.2))
  have equal : (select H).card = (select L).card := countOpposite hr ho
  have even : (select E).card = r+1 := countLine ho 0 (by omega)
  have odd : (select O).card = r+1 := countLine ho 1 (by omega)
  rw [countMiddle, Nat.add_mul, Nat.one_mul] at all
  change 2*(select H).card + (select E).card = r*(r+1)
  omega

end Thin.Square
