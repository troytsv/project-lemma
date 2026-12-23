module

public import Lemma029.Separation
public import Lemma029.Labels
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Link

theorem transport {A B C : Type} [Field A] [Field B] [Field C]
    (e : A →+* C) {p u v d : ℕ} (h : Separated A B p u v d) :
    Separated C B p u v d := by
  intro i j hj
  apply h
  rcases hj with hj|hj
  · left; apply Prod.ext
    · apply e.injective
      simpa only [mark,map_pow,map_natCast] using congrArg Prod.fst hj
    · have t := congrArg Prod.snd hj
      exact t
  · right; apply Prod.ext
    · apply e.injective
      simpa only [mark,Prod.fst_neg,map_neg,map_pow,map_natCast] using congrArg Prod.fst hj
    · have t := congrArg Prod.snd hj
      exact t

def twist91 : Label := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have q := paired_real (ZMod 7) (ZMod 13) 3 3 5 4 (by decide) (by decide)
    (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide)
    (by decide) (by decide) (by decide)
    (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide)
    (by rw [ZMod.card,ZMod.card]) (by unfold Separated; decide +kernel)
  rw [ZMod.card,ZMod.card] at q
  exact ⟨91,18,q⟩

set_option maxHeartbeats 900000 in
def twist3875 : Label := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let F := GaloisField 5 3
  let : Fintype F := Fintype.ofFinite F
  have size : Fintype.card F = 125 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 5 3 (by decide)]; decide
  let e := algebraMap (ZMod 5) F
  have ne : (-1:F) ≠ 1 := by
    have t := e.injective.ne (by decide : (-1:ZMod 5) ≠ 1)
    simpa using t
  have pa : (↑(7:ℕ):F) ≠ 0 := by
    have t := e.injective.ne (by decide : (↑(7:ℕ):ZMod 5) ≠ 0)
    rw [map_natCast,map_zero] at t
    exact t
  have q := paired_real F (ZMod 31) 31 5 7 12 (by decide) (by decide)
    (by rw [size]; decide) (by rw [ZMod.card]; decide)
    ne pa (by decide) (by rw [size]; decide) (by rw [ZMod.card]; decide)
    (by rw [size,ZMod.card]) (transport e (by unfold Separated; decide +kernel))
  rw [size,ZMod.card] at q
  exact ⟨3875,310,q⟩

end Link

end NutInc
