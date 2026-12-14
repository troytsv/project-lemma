module

public import Realize
public import SevenSeeds
public import EightSeeds
public import Physical

@[expose] public section

namespace Splice
open Zebra
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
def seven (n : ℕ) : ℕ :=
  if 8 ≤ n then 6*n else
  if n=0 then 0 else
  if n=1 then 1 else
  if n=2 then 1 else
  if n=3 then 3 else
  if n=4 then 12 else
  if n=5 then 29 else
  if n=6 then 36 else
  if n=7 then 39 else
  6*n
theorem lower7 (n : ℕ) : HasZebraPath 7 n (seven n) := by
  by_cases small : n < 10
  · interval_cases n
    · exact ⟨Fin.elim0, by intro i; exact Fin.elim0 i, by intro i; exact Fin.elim0 i⟩
    · exact to_board ok7_1.1 ok7_1.2
    · exact to_board ok7_2.1 ok7_2.2
    · exact to_board ok7_3.1 ok7_3.2
    · exact to_board ok7_4.1 ok7_4.2
    · exact to_board ok7_5.1 ok7_5.2
    · exact to_board ok7_6.1 ok7_6.2
    · exact to_board ok7_7.1 ok7_7.2
    · exact to_board ok7_8.1 ok7_8.2
    · exact to_board ok7_9.1 ok7_9.2
  have u : n%6 < 6 := Nat.mod_lt n (by decide)
  interval_cases e : n%6
  · let q := (n-12)/6
    have eq : n = 12+6*q := by unfold q; omega
    have ht : seven n = 72+36*q := by rw [seven, ite_eq_left (show 8 ≤ n by omega)]; omega
    rw [ht,eq]
    exact extend_board ok7_12.1 ok7_12.2 q
  · let q := (n-13)/6
    have eq : n = 13+6*q := by unfold q; omega
    have ht : seven n = 78+36*q := by rw [seven, ite_eq_left (show 8 ≤ n by omega)]; omega
    rw [ht,eq]
    exact extend_board ok7_13.1 ok7_13.2 q
  · let q := (n-14)/6
    have eq : n = 14+6*q := by unfold q; omega
    have ht : seven n = 84+36*q := by rw [seven, ite_eq_left (show 8 ≤ n by omega)]; omega
    rw [ht,eq]
    exact extend_board ok7_14.1 ok7_14.2 q
  · let q := (n-15)/6
    have eq : n = 15+6*q := by unfold q; omega
    have ht : seven n = 90+36*q := by rw [seven, ite_eq_left (show 8 ≤ n by omega)]; omega
    rw [ht,eq]
    exact extend_board ok7_15.1 ok7_15.2 q
  · let q := (n-10)/6
    have eq : n = 10+6*q := by unfold q; omega
    have ht : seven n = 60+36*q := by rw [seven, ite_eq_left (show 8 ≤ n by omega)]; omega
    rw [ht,eq]
    exact extend_board ok7_10.1 ok7_10.2 q
  · let q := (n-11)/6
    have eq : n = 11+6*q := by unfold q; omega
    have ht : seven n = 66+36*q := by rw [seven, ite_eq_left (show 8 ≤ n by omega)]; omega
    rw [ht,eq]
    exact extend_board ok7_11.1 ok7_11.2 q
theorem all7 (n m : ℕ) (le : m ≤ seven n) :
    Physical.existsPath 7 n m ∧ Physical.existsPath n 7 m := by
  obtain ⟨f,hf⟩ := lower7 n
  have p : Physical.existsPath 7 n m := (Physical.sameDomain _ _ _).mpr ⟨_,path_shorten le hf⟩
  exact ⟨p,(Physical.transpose _ _ _).mp p⟩
#print axioms all7
def eight (n : ℕ) : ℕ :=
  if 9 ≤ n then 8*n - (if n%6=3 then 9 else if n%6=2 ∨ n%6=4 then 8 else 7) else
  if n=0 then 0 else
  if n=1 then 1 else
  if n=2 then 1 else
  if n=3 then 3 else
  if n=4 then 12 else
  if n=5 then 34 else
  if n=6 then 41 else
  if n=7 then 48 else
  if n=8 then 55 else
  8*n - (if n%6=3 then 9 else if n%6=2 ∨ n%6=4 then 8 else 7)
theorem lower8 (n : ℕ) : HasZebraPath 8 n (eight n) := by
  by_cases small : n < 12
  · interval_cases n
    · exact ⟨Fin.elim0, by intro i; exact Fin.elim0 i, by intro i; exact Fin.elim0 i⟩
    · exact to_board ok8_1.1 ok8_1.2
    · exact to_board ok8_2.1 ok8_2.2
    · exact to_board ok8_3.1 ok8_3.2
    · exact to_board ok8_4.1 ok8_4.2
    · exact to_board ok8_5.1 ok8_5.2
    · exact to_board ok8_6.1 ok8_6.2
    · exact to_board ok8_7.1 ok8_7.2
    · exact to_board ok8_8.1 ok8_8.2
    · exact to_board ok8_9.1 ok8_9.2
    · exact to_board ok8_10.1 ok8_10.2
    · exact to_board ok8_11.1 ok8_11.2
  have u : n%6 < 6 := Nat.mod_lt n (by decide)
  interval_cases e : n%6
  · let q := (n-12)/6
    have eq : n = 12+6*q := by unfold q; omega
    have ht : eight n = 89+48*q := by rw [eight, ite_eq_left (show 9 ≤ n by omega)]; simp [e]; omega
    rw [ht,eq]
    exact extend_board ok8_12.1 ok8_12.2 q
  · let q := (n-13)/6
    have eq : n = 13+6*q := by unfold q; omega
    have ht : eight n = 97+48*q := by rw [eight, ite_eq_left (show 9 ≤ n by omega)]; simp [e]; omega
    rw [ht,eq]
    exact extend_board ok8_13.1 ok8_13.2 q
  · let q := (n-14)/6
    have eq : n = 14+6*q := by unfold q; omega
    have ht : eight n = 104+48*q := by rw [eight, ite_eq_left (show 9 ≤ n by omega)]; simp [e]; omega
    rw [ht,eq]
    exact extend_board ok8_14.1 ok8_14.2 q
  · let q := (n-15)/6
    have eq : n = 15+6*q := by unfold q; omega
    have ht : eight n = 111+48*q := by rw [eight, ite_eq_left (show 9 ≤ n by omega)]; simp [e]; omega
    rw [ht,eq]
    exact extend_board ok8_15.1 ok8_15.2 q
  · let q := (n-16)/6
    have eq : n = 16+6*q := by unfold q; omega
    have ht : eight n = 120+48*q := by rw [eight, ite_eq_left (show 9 ≤ n by omega)]; simp [e]; omega
    rw [ht,eq]
    exact extend_board ok8_16.1 ok8_16.2 q
  · let q := (n-17)/6
    have eq : n = 17+6*q := by unfold q; omega
    have ht : eight n = 129+48*q := by rw [eight, ite_eq_left (show 9 ≤ n by omega)]; simp [e]; omega
    rw [ht,eq]
    exact extend_board ok8_17.1 ok8_17.2 q
theorem all8 (n m : ℕ) (le : m ≤ eight n) :
    Physical.existsPath 8 n m ∧ Physical.existsPath n 8 m := by
  obtain ⟨f,hf⟩ := lower8 n
  have p : Physical.existsPath 8 n m := (Physical.sameDomain _ _ _).mpr ⟨_,path_shorten le hf⟩
  exact ⟨p,(Physical.transpose _ _ _).mp p⟩
#print axioms all8
end Splice
