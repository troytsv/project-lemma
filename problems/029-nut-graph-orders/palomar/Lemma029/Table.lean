module

public import Lemma029.Cyclotomic
public import Lemma029.Orthogonal
public import Lemma029.OddLabel

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

def Label.C (n : ℕ) (h : 3≤n := by decide) (o : n%2=1 := by decide) : Label := by
  let : NeZero n := ⟨by omega⟩
  exact ⟨n,2,ZMod n,inferInstance,inferInstance,ZMod.card n,Nut19.near,by
    rw [Nat.cast_ofNat]; exact oddGood h (Nat.odd_iff.mpr o)⟩

open Label
local infixl:72 " ⊠ " => Label.prod

def examples : List Example := [
  ⟨.meet, 17, I 3 ⊠ K 3 ⊠ D 6 2, K 4⟩,
  ⟨.meet, 17, I 9 ⊠ K 15, K 4 ⊠ K 7⟩,
  ⟨.disj, 17, K 15 ⊠ I 49, I 1⟩,
  ⟨.meet, 17, C 23, K 5 ⊠ K 24⟩,
  ⟨.meet, 17, I 5 ⊠ K 15 ⊠ J 7, K 4⟩,
  ⟨.disj, 17, K 35, I 4 ⊠ K 3 ⊠ C 17⟩,
  ⟨.meet, 17, I 5 ⊠ p13 ⊠ K 27, K 4⟩,
  ⟨.disj, 17, I 7 ⊠ K 5 ⊠ K 25, I 4 ⊠ K 6 ⊠ K 6⟩,
  ⟨.meet, 34, K 64, C 63⟩,
  ⟨.meet, 17, K 23 ⊠ C 25, K 11 ⊠ K 24⟩,
  ⟨.disj, 17, I 5 ⊠ K 17 ⊠ K 35, I 8 ⊠ K 6⟩,
  ⟨.disj, 17, p25 ⊠ trip, I 9 ⊠ K 6 ⊠ K 6⟩,
  ⟨.meet, 167, I 110, K 3⟩,
  ⟨.disj, 17, I 51 ⊠ K 45, K 154⟩,
  ⟨.meet, 17, I 9 ⊠ K 7 ⊠ K 45, K 4 ⊠ K 22⟩,
  ⟨.meet, 17, K 5 ⊠ J 6, K 8 ⊠ D 8 3⟩,
  ⟨.meet, 17, Link.twist3875, K 6⟩,
  ⟨.disj, 17, p31 ⊠ K 125, I 14 ⊠ K 6⟩,
  ⟨.disj, 23, I 2, I 45 ⊠ K 7⟩,
  ⟨.meet, 43, K 4 ⊠ K 10 ⊠ K 41, I 27⟩,
  ⟨.disj, 17, o119, K 18 ⊠ C 45⟩,
  ⟨.disj, 17, C 7 ⊠ K 125, I 4 ⊠ K 6 ⊠ p31⟩,
  ⟨.disj, 34, I 8 ⊠ C 19 ⊠ K 20, p31⟩,
  ⟨.disj, 17, I 9 ⊠ K 27, K 10 ⊠ Link.twist91⟩,
  ⟨.meet, 167, C 275, K 6⟩,
  ⟨.meet, 17, K 3 ⊠ K 27 ⊠ p43, K 4 ⊠ K 130⟩,
  ⟨.meet, 167, I 11 ⊠ J 5, I 9⟩]

def orders : List ℕ := [2839, 6103, 12631, 16711, 27319, 28339, 30379, 34459, 37519, 45679, 57103, 58939, 59953, 59959, 60163, 62203, 66691, 77299, 79741, 94901, 112183, 116059, 120751, 127891, 129091, 129931, 143119]

set_option maxHeartbeats 1500000 in
theorem checked : examples.all Example.test = true ∧ examples.map Example.order = orders := by
  decide +kernel

theorem supplied : ∀ n ∈ orders, Nut19.ExistsNutOfOrder n := by
  intro n h
  rw [← checked.2] at h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact x.valid (List.all_eq_true.mp checked.1 x hx)

end NutInc
