module

public import Lemma029.BundleFields
public import Lemma029.Layout

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Bundle
open Link Label

theorem fromPieces (A B : Type) [Field A] [Field B] [Fintype A] [Fintype B]
    (u v p d : ℕ) [Fact p.Prime] (o : Odd u) (t : Odd v)
    (ha : 2*u = Fintype.card A - 1) (hb : v ∣ Fintype.card B - 1)
    (ne : (-1:A) ≠ 1) (pa : (p:A) ≠ 0) (pb : (p:B) ≠ 0)
    (a' : (Fintype.card A : ZMod p) ≠ 1) (b' : (Fintype.card B : ZMod p) ≠ 1)
    (size : d*(2*u*v) = (Fintype.card A-1)*(Fintype.card B-1))
    (test : Separated A B p u v d)
    : ∃ R : Rel (A × B), Blocks R (↑(2*u*v):ℝ) := by
  obtain ⟨X,a⟩ := parts A u (by rw [← ha]; exact dvd_mul_left _ _)
  obtain ⟨Y,b⟩ := parts B v hb
  have c := joinCard a b o ne
  have up : 0 < u := o.pos
  have vp : 0 < v := t.pos
  have g : Good (allowed (Link.join X Y)) (Link.join X Y).card := by
    refine linkedGood _ (by rw [c]; positivity) (joinUnit a b) joinNeg (joinMul a b) ?_
    apply Shift.spreadInj _ p d a' b'
    exact Shift.cover _ p d (by rw [c]; exact size) (stays a b pa pb d) (injection a b o t pa pb test)
  have blocks := build _ (joinUnit a b) (joinMul a b) g (half a b o t ne ha)
  rw [c] at blocks
  exact ⟨_,blocks⟩

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
variable {R : Rel (I × A)} {S : Rel B} {r s : ℝ}

theorem obstruct [Nonempty I] [Nonempty A] [Nonempty B]
    (C : Blocks R r) (H : Good S s) (t : ∀ b, ¬S b b)
    (bal : balance A B r s) (ne : distinct A B r s)
    (no : ¬tensorAt (Fintype.card I*(Fintype.card A+Fintype.card B)) R) :
    Beyond (Fintype.card I*(Fintype.card A+Fintype.card B)) := by
  have card : Fintype.card (W I A B) = Fintype.card I*(Fintype.card A+Fintype.card B) := by
    simp [W,Fintype.card_prod,Fintype.card_sum,mul_add]
  obtain ⟨nut',vert,edge⟩ := complete C H t bal ne
  refine ⟨W I A B,inferInstance,card,graph C H t,nut',vert,edge,?_⟩
  intro layout
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  apply no
  rw [← card]
  apply layout.2 (I × A) inferInstance Sum.inl (i,a) Sum.inl_injective
  rintro (⟨j,c⟩|⟨j,c⟩)
  · obtain ⟨p,h,_⟩ := cross C H t i j a c b b
    exact iff_of_true ⟨p,h⟩ ⟨(j,c),rfl⟩
  constructor
  · rintro ⟨p,e⟩
    have h := invariant C H t ne p (.inl (i,a))
    simp [e,side] at h
  · rintro ⟨_,h⟩;contradiction

set_option maxHeartbeats 1500000 in
theorem beyond119467 : Beyond 119467 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 619) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  obtain ⟨U,h⟩ := fromPieces (ZMod 619) (ZMod 103) 309 3 5 34 (by decide) (by decide)
    (by rw [ZMod.card]) (by rw [ZMod.card]; decide)
    (by decide) (by decide) (by decide)
    (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide)
    (by rw [ZMod.card,ZMod.card]) (by unfold Separated; decide +kernel)
  have g : Blocks U 1854 := by norm_num at h;exact h
  have label : realizes 90 5 := by
    have hy := ((Label.I 15).prod (K 6)).ok
    exact_mod_cast hy
  obtain ⟨Z,gz,nz,cz,S,H⟩ := label
  have b : balance (ZMod 103) Z 1854 5 := by rw [balance,ZMod.card,cz];norm_num
  have e : distinct (ZMod 103) Z 1854 5 := by rw [distinct,ZMod.card,cz];norm_num
  have w := obstruct g H (Diag.simpleOfLarge H (by norm_num)) b e (by
    rw [ZMod.card,ZMod.card,cz]
    exact Layout.noTensor (by rw [Fintype.card_prod,ZMod.card,ZMod.card]) g.good.reg)
  rw [ZMod.card,ZMod.card,cz] at w
  exact w

theorem order119467 : Nut19.ExistsNutOfOrder 119467 := beyond119467.valid
end Bundle

end NutInc
