module

public import Lemma029.DiagMoves
public import Lemma029.Labels
public import Lemma029.OddLabel

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Diag

open Nut19

variable {n : ℕ} [NeZero n] {D E : Rel (ZMod n)} {u v : ℕ}

theorem simpleOfLarge {A : Type} [Fintype A] {R : Rel A} {r : ℝ}
    (H : Good R r) (large : 1 < r) (i : A) : ¬R i i := by
  intro e
  have eq (j : A) : R i j ↔ i=j := by
    constructor
    · intro g
      obtain ⟨f,_,a,b⟩ := H.act e g
      exact a.symm.trans b
    · rintro rfl; exact e
  have x := H.reg i
  simp only [row,eq,Fintype.sum_ite_eq] at x
  exact large.ne x

theorem byLabels (o : Odd n) (C : Base D E u v)
    (a b : Label)
    (valid : u*v*a.deg*b.deg = a.size*b.size ∧
      u*a.deg+b.size ≠ v*b.deg+a.size ∧ 1 < b.deg) :
    ExistsNutOfOrder (n*(a.size+b.size)) := by
  obtain ⟨X,f,wa,cx,R,F⟩ := a.ok
  obtain ⟨Y,g,wb,cy,S,H⟩ := b.ok
  rw [← cx,← cy]
  obtain ⟨bal,ne,hi⟩ := valid
  have t : clear E S := fun _ i _ => simpleOfLarge H (by exact_mod_cast hi) i
  apply make C F H t o
  · rw [balanced,cx,cy]; exact_mod_cast bal
  · rw [distinct,cx,cy]; exact_mod_cast ne

def RuleCheck (u v : ℕ) (a b : Label) :=
  u*v*a.deg*b.deg = a.size*b.size ∧ u*a.deg+b.size ≠ v*b.deg+a.size ∧ 1<b.deg

theorem cyclic (a b : Label) (c : ℕ) (ok : RuleCheck 2 2 a b ∨ RuleCheck 2 1 a b) (card : a.size+b.size=c)
    (n : ℕ) (hn : 3≤n) (o : Odd n) : ExistsNutOfOrder (c*n) := by
  let : NeZero n := ⟨by omega⟩
  have C : Base (near (n:=n)) near (↑(2:ℕ)) (↑(2:ℕ)) := by
    have g := oddGood hn o
    have loop (i : ZMod n) : ¬near i i := by
      have nz : (1:ZMod n) ≠ 0 := by
        intro h
        have x : (-1:ZMod n) = 1 := by simp [h]
        have := ZMod.neg_one_eq_one_iff.mp x
        omega
      rintro (e|e) <;> exact nz (add_left_cancel (e.symm.trans (add_zero i).symm))
    push_cast
    exact ⟨g,g,.inl rfl,loop,fun _ => .inl rfl⟩
  rw [mul_comm,← card]
  rcases ok with ok|ok
  · exact byLabels o C a b ok
  · exact byLabels (u:=2) (v:=1) o
      ⟨C.first,by rw [Nat.cast_one]; exact diagGood _,.inr rfl,C.simple,C.step⟩ a b ok

theorem cycle (a b : Label) (c : ℕ) (ok : RuleCheck 2 2 a b) (card : a.size+b.size=c)
    (n : ℕ) (hn : 3≤n) (o : Odd n) : ExistsNutOfOrder (c*n) :=
  cyclic a b c (.inl ok) card n hn o

theorem blocks (n : ℕ) (hn : 3≤n) (o : Odd n) (a b : Label)
    (ok : RuleCheck (n-1) 1 a b) : ExistsNutOfOrder (n*(a.size+b.size)) := by
  let : NeZero n := ⟨by omega⟩
  have C : Base (clique (ZMod n)) Eq (↑(n-1:ℕ)) (↑(1:ℕ)) := by
    have g := cliqueGood (ZMod n) (by rw [ZMod.card]; omega)
    rw [ZMod.card] at g
    rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
    refine ⟨g,diagGood _,.inr rfl,fun i h => h rfl,?_⟩
    intro i e
    have h : (1:ZMod n) = 0 := add_left_cancel (e.symm.trans (add_zero i).symm)
    have x : (-1:ZMod n) = 1 := by simp [h]
    have := ZMod.neg_one_eq_one_iff.mp x
    omega
  exact byLabels o C a b ok

theorem multipliers (p : ℕ) [Fact p.Prime] (o : Odd p) (u : ℕ) (S : Finset (ZMod p))
    (count : S.card = u) (lo : 0 < u) (hi : u < p) (z : 0 ∉ S) (step : 1 ∈ S)
    (neg : ∀ x ∈ S, -x ∈ S) (cl : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S)
    (a b : Label) (valid : RuleCheck u u a b ∨ RuleCheck u 1 a b) :
    ExistsNutOfOrder (p*(a.size+b.size)) := by
  have g : Good (torus S) u := by rw [← count]; exact stepGood (by omega) (by omega) z neg cl
  have loop (i : ZMod p) : ¬torus S i i := by simp [torus,z]
  have adv (i : ZMod p) : torus S i (i+1) := by simp [torus,step]
  rcases valid with v|v
  · exact byLabels (u:=u) (v:=u) o ⟨g,g,.inl rfl,loop,adv⟩ a b v
  · exact byLabels (u:=u) (v:=1) o
      ⟨g,by rw [Nat.cast_one]; exact diagGood _,.inr rfl,loop,adv⟩ a b v

end Diag

end NutInc
