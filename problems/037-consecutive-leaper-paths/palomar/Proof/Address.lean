/- The two middle-coordinate tests separate the three kinds of addresses.
   Central squares pass both, diagonal witnesses pass neither, and ports
   pass exactly one. -/
module

public import Proof.SideCheck
public import Proof.StairCheck

@[expose] public section

namespace Thin.Gem
open ThinWrap

variable {r : Int} {x y : Node}

theorem hop.flip {p q : V} (e : hop r p q) : hop r q p := by
  rcases e with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl ⟨Or.symm a,Or.symm b⟩
  exact .inr ⟨Or.symm a,Or.symm b⟩

theorem addr_ok (hr : 3≤r) (a : allowed r x) :
    within r (address r x) ∧ ((address r x).1≤2*r ∨ medial r (address r x).2) := by
  cases x with
  | base p =>
    simp only [allowed,matrix] at a
    simp only [address,centre,within,medial]
    omega
  | via p =>
    change matrix r p ∧ source r p at a
    have t := stair_data hr a
    exact ⟨t.1,.inl (show (stair r p).1≤2*r by have := t.2.1; omega)⟩
  | port c p =>
    change panels r c p at a
    obtain ⟨w,test⟩ := side_data hr a
    refine ⟨w,?_⟩
    by_cases h : medial r (side r c p).2
    · exact .inr h
    exact .inl (test.mpr h).2

private theorem centre_medial {p : V} (a : matrix r p) :
    medial r (centre r p).1 ∧ medial r (centre r p).2 := by
  unfold matrix at a
  simp only [medial,centre]
  omega

private theorem centre_stair {p q : V} (hr : 3≤r)
    (a : matrix r p) (b : matrix r q ∧ source r q) : centre r p ≠ stair r q := by
  intro eq
  have t := (centre_medial a).2
  rw [eq] at t
  exact (stair_data hr b).2.2.1 t

private theorem centre_side {p q : V} {c : Int} (hr : 3≤r)
    (a : matrix r p) (b : panels r c q) : centre r p ≠ side r c q := by
  intro eq
  have t := centre_medial a
  rw [eq] at t
  exact (side_data hr b).2.mp t.1 t.2

private theorem stair_side {p q : V} {c : Int} (hr : 3≤r)
    (a : matrix r p ∧ source r p) (b : panels r c q) : stair r p ≠ side r c q := by
  intro eq
  have t := (side_data hr b).2
  rw [← eq] at t
  have info := stair_data hr a
  have lo := (t.mpr info.2.2.1).1
  have hi := info.2.1
  omega

theorem addr_inj (hr : 3≤r) (a : allowed r x) (b : allowed r y)
    (h : address r x=address r y) : x=y := by
  cases x <;> cases y <;> simp only [allowed,address] at a b h
  · apply congrArg Node.base
    simp only [centre,Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  · exact (centre_stair hr a b h).elim
  · exact (centre_side hr a b h).elim
  · exact (centre_stair hr b a h.symm).elim
  · exact congrArg Node.via (stair_inj hr a b h)
  · exact (stair_side hr a b h).elim
  · exact (centre_side hr b a h.symm).elim
  · exact (stair_side hr b a h.symm).elim
  obtain ⟨rfl,rfl⟩ := side_inj hr a b h
  rfl

private theorem diag_hop {p q : V} (hr : 3≤r) (b : matrix r q ∧ source r q)
    (h : p=q ∨ p=ahead r q) : hop r (centre r p) (stair r q) := by
  have jumps := (stair_data hr b).2.2.2
  rcases h with e | e
  · rw [e]
    exact jumps.1
  rw [e]
  exact jumps.2

theorem addr_hop (hr : 3≤r) (a : allowed r x) (b : allowed r y)
    (h : link r x y) : hop r (address r x) (address r y) := by
  cases x <;> cases y <;> simp only [allowed,address] at a b ⊢
  · exact False.elim h
  · exact diag_hop hr b h
  · exact (leave_hop hr b h).flip
  · exact (diag_hop hr a h).flip
  · exact False.elim h
  · exact False.elim h
  · exact leave_hop hr a h
  · exact False.elim h
  simp only [link] at h
  obtain ⟨rfl,d⟩ := h
  exact side_hop hr a b d

end Thin.Gem
