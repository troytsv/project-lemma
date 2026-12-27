module

public import Proof.Pay
public import Proof.Interior
public import Proof.CornerMap
public import Proof.OddCount
public import Proof.RimCount

@[expose] public section
namespace Thin.Square
open Zebra Finset

variable {r m : ℕ} {f : Fin m → Sq r} {c : Bool}

def limitAt (r : ℕ) (c : Bool) :=
  if r%2=1 then 2*(r+1)*(3*r+1)-(r+1)+quota c 2
  else 2*(r+1)*(3*r+1)-(2*r+2)+quota c 3

theorem nontrivial (hr : 3≤r) (c : Bool) : 5≤limitAt r c := by
  have := Nat.mul_le_mul_right (3*r+1) (show 4 ≤ 2*(r+1) by omega)
  unfold limitAt
  split <;> omega

def anySite (_ : Sq r) := True

theorem odd_rule (hr : 3≤r) (ho : r%2=1) :
    Permit (Leap r) anySite (covered r) (high r) (seam r) mate := by
  intro u v w _ e d h
  by_cases b : rim v
  · exact .inl (mem_select v |>.mpr b)
  exact .inr (odd_neighbors hr ho b e d h)

theorem even_rule (hr : 3≤r) (he : r%2=0) :
    Permit (Leap r) black (coveredOdd r) (dark r) ∅ id := by
  intro u v w o e d h
  by_cases b : rim v
  · exact .inl (mem_select v |>.mpr ⟨b,o⟩)
  rcases even_neighbors hr he b o e d h with a|a
  · exact .inr (.inl a)
  exact .inr (.inr (.inl a))

private theorem unused {S : Finset (Sq r)} (t : IsPath (Leap r) f)
    (all : ∀ v ∈ S, ∃ j, interior false j ∧ f j=v)
    (i : Fin m) (s : i.val=0 ∨ i.val+1=m) : f i ∉ S := by
  intro a
  obtain ⟨j,v,e⟩ := all _ a
  have := t.1 e
  subst j
  simp only [interior,Bool.false_eq_true,false_or] at v
  omega

/-- The bound is on all physical walks with no repeated square.
    The two end visits of a longest path are in corner squares,
    both of odd colour for even r. -/
theorem cap (hr : 3≤r) (t : IsPath (Leap r) f) (z : c=true → Closes (Leap r) f) :
    m ≤ limitAt r c ∧ (m=limitAt r c → c=false →
      ∀ i : Fin m, i.val=0 ∨ i.val+1=m → out (f i) ∧ (r%2=0 → black (f i))) := by
  by_cases h : 5≤m
  · unfold limitAt
    split
    · rename_i ho
      have a : (used c f anySite).card+quota c 2=m := size_used f c h
      obtain ⟨b,y⟩ := charge h t z (odd_rule hr ho)
      have d := oddCapacity hr ho
      have e := covered_count r
      refine ⟨by omega,?_⟩
      intro tight hc i s
      have all := y (by omega)
      subst c
      exact ⟨fun l => unused t all i s ((mem_select _).mpr l),by intro;omega⟩
    rename_i he
    have ev : r%2=0 := by omega
    obtain ⟨a,a'⟩ := steps_count h t z
    obtain ⟨b,y⟩ := charge h t z (even_rule hr ev)
    have d := evenCapacity hr ev
    simp only [card_empty,Nat.add_zero] at b y
    refine ⟨by omega,?_⟩
    intro tight hc i s
    have o := a' (by omega) hc i s
    have all := y (by omega)
    subst c
    exact ⟨fun l => unused t all i s ((mem_select _).mpr ⟨l,o⟩),fun _ => o⟩
  have := nontrivial hr c
  exact ⟨by omega,by intro;omega⟩

end Thin.Square
