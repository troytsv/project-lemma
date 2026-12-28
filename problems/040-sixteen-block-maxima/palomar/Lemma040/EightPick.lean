module

public import Lemma040.EightWorld

@[expose] public section

namespace Eight
open Column Finset
set_option autoImplicit false

/-- A single pool of remaining point IDs works for every test of a row. -/
def Pool (s : Pos) (a : Family) (U : Finset Point) : Prop :=
  ∀ p : Nat → Bool, (univ.filter (fun i : Point => p (a.row i))).card =
    (s.paid.filter p).length + (U.filter (fun i => p (a.row i))).card

private theorem pickRows (a : Family) (F : List Nat) (nd : F.Nodup)
    (hits : ∀ y ∈ F, ∃ i, a.row i = y) :
    ∃ U : Finset Point, ∀ p : Nat → Bool,
      (univ.filter (fun i : Point => p (a.row i))).card =
        (F.filter p).length + (U.filter (fun i => p (a.row i))).card := by
  revert nd hits
  induction F with
  | nil =>
    intro _ _
    exact ⟨univ, fun p => by simp⟩
  | cons y ys ih =>
    intro nd hits
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨U,rest⟩ := ih tail (fun z hz => hits z (List.mem_cons.mpr (.inr hz)))
    -- No point with the head's row has been paid for the tail.
    let same : Nat → Bool := fun z => z == y
    have empty : ys.filter same = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro z hz eq
      have e : z = y := eq_of_beq eq
      exact fresh (e ▸ hz)
    have avail : 0 < (U.filter (fun i => same (a.row i))).card := by
      have e := rest same
      rw [empty, List.length_nil, Nat.zero_add] at e
      rw [← e]
      obtain ⟨i,hi⟩ := hits y (List.mem_cons.mpr (.inl rfl))
      exact Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by simp [same,hi]⟩⟩
    obtain ⟨k,hk⟩ := Finset.card_pos.mp avail
    obtain ⟨inU,test⟩ := mem_filter.mp hk
    have row : a.row k = y := eq_of_beq test
    refine ⟨U.erase k, ?_⟩
    intro p
    have shrink : (U.erase k).filter (fun i => p (a.row i)) =
        (U.filter (fun i => p (a.row i))).erase k := by
      ext i
      simp only [mem_filter, mem_erase, and_assoc]
    rw [rest p, shrink]
    by_cases hy : p y = true
    · have yes : k ∈ U.filter (fun i => p (a.row i)) :=
        mem_filter.mpr ⟨inU, by rw [row]; exact hy⟩
      rw [List.filter_cons_of_pos hy, List.length_cons, ← card_erase_add_one yes]
      omega
    · have no : k ∉ U.filter (fun i => p (a.row i)) := by
        intro h
        exact hy (row ▸ (mem_filter.mp h).2)
      rw [List.filter_cons_of_neg hy, erase_eq_of_notMem no]

theorem pick {s : Pos} {a : Family} (h : Occurs s a) (nd : s.paid.Nodup) :
    ∃ U, Pool s a U :=
  pickRows a s.paid nd h.present

theorem Pool.card {s : Pos} {a : Family} {U : Finset Point} (hu : Pool s a U) :
    U.card = left s := by
  have eq := hu (fun _ => true)
  have allPaid : s.paid.filter (fun _ => true) = s.paid :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [allPaid] at eq
  simp [Point] at eq
  unfold left
  omega

theorem Pool.get {s : Pos} {a : Family} {U : Finset Point} (hu : Pool s a U)
    {j : Nat} (hj : j < 16) :
    (rems s)[j]?.getD 0 = (U.filter (fun i => (a.row i).testBit j)).card := by
  have eq := hu (fun x => x.testBit j)
  change pop a.row j = occ s.paid j + (U.filter (fun i => (a.row i).testBit j)).card at eq
  rw [a.load j hj] at eq
  rw [rems, vec, List.getElem?_map, List.getElem?_range hj]
  change 8 - occ s.paid j = _
  rw [eq, Nat.add_sub_cancel_left]

end Eight
