module

public import Lemma029.SignMoves
public import Lemma029.Outside

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc


theorem binaryReal (h : ℕ) :
    realizes ((2^(h+1))^2) ((2:ℝ)^(h+1)*(2^(h+1)+1)/2) := by
  obtain ⟨A,g,f,Q,c,H⟩ := Binary.existsForm h
  refine ⟨A,f,inferInstance,c,Binary.linked Q,?_⟩
  have e := Binary.polarGood H (by exact neg_neg_of_pos (by positivity))
  rw [c] at e
  push_cast at e
  convert e using 1
  ring

theorem branch (k c : ℕ) (hk : 2 ≤ k) (ek : Even k) (oc : Odd c) (d : ℝ)
    (x : realizes c d) (ratio : 15*d=2*c)
    (y : realizes (k^2) ((k:ℝ)*(k+1)/2)) :
    Outside (17*(c*(k+1)+8*k^2)) := by
  obtain ⟨A,f,wa,ca,R,F⟩ := x
  obtain ⟨B,g,wb,cb,S,H⟩ := y
  have u := F.timesGood (cliqueGood (Fin (k+1)) (by simp; omega))
  rw [Fintype.card_fin] at u
  push_cast at u
  rw [add_sub_cancel_right] at u
  have eq : 17*(c*(k+1)+8*k^2) =
      17*Fintype.card (A × Fin (k+1)) + Nat.choose 17 2 * Fintype.card B := by
    rw [Fintype.card_prod,Fintype.card_fin,ca,cb,show Nat.choose 17 2 = 136 by decide]
    ring
  rw [eq]
  apply outside .meet (by decide) u H
  · rw [balanced,Fintype.card_prod,Fintype.card_fin,ca,cb]
    simp only [Rule.val]; push_cast
    linear_combination -(k:ℝ)^2*(k+1) * ratio
  · rw [distinct,Fintype.card_prod,Fintype.card_fin,ca,cb]
    simp only [Rule.val]; push_cast
    intro e
    have zero : (d+k)*((k:ℝ)-15) = 0 := by
      linear_combination e - ((k:ℝ)+1)*ratio
    have pos : 0 < d+(k:ℝ) := add_pos_of_pos_of_nonneg F.pos (by positivity)
    have bad : k=15 := by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left pos.ne')
    rw [bad] at ek; exact (by decide : ¬Even 15) ek
  · rw [Fintype.card_prod,Fintype.card_fin,ca]
    have h1 : Odd (k+1) := by obtain ⟨a,ha⟩ := ek; exact ⟨a,by omega⟩
    have h2 := (show Odd 17 by decide).mul (oc.mul h1)
    rw [show Nat.choose 17 2 = 136 by decide]
    rw [Nat.odd_iff] at h2
    omega

theorem twoBranches (h : ℕ) :
    let k := 2^(h+1)
    Outside (17*(45*(k+1)+8*k^2)) ∧ Outside (17*(15*(k+1)+8*k^2)) := by
  let k := 2^(h+1)
  have lo : 2≤k := by have : 0<2^h := by positivity
                      unfold k; rw [pow_succ]; omega
  have ek : Even k := ⟨2^h,by unfold k; rw [pow_succ]; omega⟩
  have r := binaryReal h
  refine ⟨branch k 45 lo ek (by decide) 6 ?_ (by norm_num) ?_,
    branch k 15 lo ek (by decide) 2 ?_ (by norm_num) ?_⟩
  · have w := (Label.prod (Label.I 3) (Label.D 6 2)).ok
    exact_mod_cast (show realizes 45 (↑(6:ℕ):ℝ) from w)
  · unfold k; push_cast; exact r
  · have w := (Label.prod (Label.I 5) (Label.K 3)).ok
    exact_mod_cast (show realizes 15 (↑(2:ℕ):ℝ) from w)
  · unfold k; push_cast; exact r

end NutInc
