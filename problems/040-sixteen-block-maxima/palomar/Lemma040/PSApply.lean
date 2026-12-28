module

public import Lemma040.PSCharge
public import Lemma040.PSArith

@[expose] public section

namespace Capacity16.Pencil7.Pay
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000

def family (xs : List Nat) : Family := (xs.map cells).toFinset

/-- Test lists are compared as physical sets against the normalized record. -/
def oriented (r : Nat) (hit ban : List Nat) : Bool :=
  decide (family hit = required r) && decide (family ban = tests \ allowed r)

def commonTest (p : Price) (hit ban : List Nat) : Bool :=
  accept p hit ban && decide (21*p.S + 4*p.T ≤ 72*p.d) &&
    decide (21*p.S < 72*p.d) && decide (40*p.S + 7*p.T < 137*p.d)

def Hits (B : Family) (m : Nat) : Prop := ∀ X ∈ B, (X ∩ cells m).Nonempty

variable {k v r : Nat} {B : Family} {u : Mask → Nat}
    {p : Price} {hit ban : List Nat}

private theorem mem_family {xs : List Nat} {x : Nat} (hx : x ∈ xs) :
    cells x ∈ family xs := by
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem from_normal (n : Normal k v r B u) (ok : oriented r hit ban = true) :
    Applies B hit ban := by
  simp only [oriented,Bool.and_eq_true,decide_eq_true_eq] at ok
  constructor
  · intro X hX m hm
    have f : cells m ∈ required r := ok.1 ▸ mem_family hm
    exact n.wt.meet X hX _ (n.must f)
  · intro m hm h
    have bad : cells m ∈ tests \ allowed r := ok.2 ▸ mem_family hm
    obtain ⟨yes,no⟩ := mem_sdiff.mp bad
    exact no (n.tests_ok _ h yes)

theorem Applies.add {m : Nat} (ok : Applies B hit ban) (h : Hits B m) :
    Applies B (m :: hit) ban := by
  refine ⟨?_,ok.absent⟩
  intro X hX x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact h X hX
  · exact ok.meets X hX x hx

/-- If one member misses the first side, its intersection with every other
    member supplies a label on the second side. No extra test is assumed. -/
theorem split (n : Normal k v r B u) : Hits B 15872 ∨ Hits B 49663 := by
  classical
  by_cases h : Hits B 15872
  · exact .inl h
  refine .inr ?_
  unfold Hits at h
  obtain ⟨X,hX⟩ := not_forall.mp h
  obtain ⟨hx,miss⟩ := not_forall.mp hX
  intro Y hy
  obtain ⟨i,hi⟩ := n.wt.meet X hx Y hy
  obtain ⟨a,b⟩ := mem_inter.mp hi
  have cover : range 16 ⊆ cells 15872 ∪ cells 49663 := by decide +kernel
  rcases mem_union.mp (cover (n.wt.sub X hx a)) with l|r
  · exact (miss ⟨i,mem_inter.mpr ⟨a,l⟩⟩).elim
  · exact ⟨i,mem_inter.mpr ⟨b,r⟩⟩

theorem consequence (n : Normal k v r B u) (pos : 0 < k)
    (ap : Applies B hit ban) (ok : commonTest p hit ban = true) :
    7*v ≤ 24*k ∧ (7*v = 24*k → 21 ∣ k) ∧ ¬ (v = 137 ∧ k = 40) := by
  simp only [commonTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact arithmetic pos (ordinary n ap ok.1.1.1) ok.1.1.2 ok.1.2 ok.2

end Capacity16.Pencil7.Pay
