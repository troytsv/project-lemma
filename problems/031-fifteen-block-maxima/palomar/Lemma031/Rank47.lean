module

public import Lemma031.Core15

@[expose] public section

namespace Stars15.Wide

/-- The three unordered units, in pair order ab ac ad ae bc bd be cd ce de. -/
def Seven47 (a b c d e : Edge) : Prop :=
  (extra a b = 3 ∧ extra a c = 0 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 2 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 2 ∧ extra a c = 0 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 1 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 1 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 1 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 1 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 1)

set_option maxHeartbeats 360000 in
/-- Six score comparisons suffice for the seven possible maxima. -/
theorem rank47 (ab ac ad ae bc bd be cd ce de : ℕ)
    (total : ab + ac + ad + ae + bc + bd + be + cd + ce + de = 3)
    (h1 : 16*ac + 8*ab + 4*ad + 3*bc + 2*cd + bd ≤ 16*ab + 8*ac + 4*ad + 3*bc + 2*bd + cd)
    (h2 : 16*ab + 8*ad + 4*ac + 3*bd + 2*bc + cd ≤ 16*ab + 8*ac + 4*ad + 3*bc + 2*bd + cd)
    (h3 : 16*ab + 8*bc + 4*bd + 3*ac + 2*ad + cd ≤ 16*ab + 8*ac + 4*ad + 3*bc + 2*bd + cd)
    (h4 : 16*ab + 8*ac + 4*ae + 3*bc + 2*be + ce ≤ 16*ab + 8*ac + 4*ad + 3*bc + 2*bd + cd)
    (h5 : 16*ab + 8*ad + 4*ae + 3*bd + 2*be + de ≤ 16*ab + 8*ac + 4*ad + 3*bc + 2*bd + cd)
    (h6 : 16*cd + 8*ac + 4*ce + 3*ad + 2*de + ae ≤ 16*ab + 8*ac + 4*ad + 3*bc + 2*bd + cd) :
  (ab = 3 ∧ ac = 0 ∧ ad = 0 ∧ ae = 0 ∧ bc = 0 ∧ bd = 0 ∧ be = 0 ∧ cd = 0 ∧ ce = 0 ∧ de = 0) ∨
  (ab = 2 ∧ ac = 1 ∧ ad = 0 ∧ ae = 0 ∧ bc = 0 ∧ bd = 0 ∧ be = 0 ∧ cd = 0 ∧ ce = 0 ∧ de = 0) ∨
  (ab = 2 ∧ ac = 0 ∧ ad = 0 ∧ ae = 0 ∧ bc = 0 ∧ bd = 0 ∧ be = 0 ∧ cd = 1 ∧ ce = 0 ∧ de = 0) ∨
  (ab = 1 ∧ ac = 1 ∧ ad = 1 ∧ ae = 0 ∧ bc = 0 ∧ bd = 0 ∧ be = 0 ∧ cd = 0 ∧ ce = 0 ∧ de = 0) ∨
  (ab = 1 ∧ ac = 1 ∧ ad = 0 ∧ ae = 0 ∧ bc = 1 ∧ bd = 0 ∧ be = 0 ∧ cd = 0 ∧ ce = 0 ∧ de = 0) ∨
  (ab = 1 ∧ ac = 1 ∧ ad = 0 ∧ ae = 0 ∧ bc = 0 ∧ bd = 1 ∧ be = 0 ∧ cd = 0 ∧ ce = 0 ∧ de = 0) ∨
  (ab = 1 ∧ ac = 1 ∧ ad = 0 ∧ ae = 0 ∧ bc = 0 ∧ bd = 0 ∧ be = 0 ∧ cd = 0 ∧ ce = 0 ∧ de = 1) := by
  have lead : ac ≤ ab := by clear h2 h3 h4 h5 h6; omega
  have nextEdge : ad ≤ ac := by clear h1 h3 h4 h5 h6; omega
  have sparse (h : ac = 0) : ad + ae + bc + bd + be + ce + de = 0 := by
    have z : ad + bc + bd = 0 := by clear h1 h2 h4 h5 h6; omega
    clear h1 h2 h3
    by_cases edge : ab ≤ 1
    · have low : cd ≤ 1 := by omega
      by_cases none : cd = 0
      · omega
      omega
    omega
  have lead : ac ≤ ab := by clear h2 h3 h4 h5 h6; omega
  have second : ad ≤ ac := by clear h1 h3 h4 h5 h6; omega
  have cases : (ab = 3) ∨ (ab = 2 ∧ ac = 1) ∨ (ab = 2 ∧ cd = 1) ∨
      (ab = 1 ∧ ac = 1 ∧ ad = 1) ∨ (ab = 1 ∧ ac = 1 ∧ bc = 1) ∨
      (ab = 1 ∧ ac = 1 ∧ bd = 1) ∨ (ab = 1 ∧ ac = 1 ∧ de = 1) := by
    by_cases zero : ac = 0
    · have z : ad + bc + bd = 0 := by clear h1 h2 h4 h5 h6; omega
      clear h1 h2 h3
      have few : cd ≤ 1 := by clear h4 h5; omega
      have none : ae + be + ce + de = 0 := by
        by_cases zz : cd = 0
        · clear h6; omega
        have low : ae + be = 0 := by clear h5 h6; omega
        by_cases enough : 2 ≤ ab
        · omega
        clear h4 h5; omega
      clear h4 h5 h6
      omega
    clear h2 h3 h5 h6
    have ac1 : ac = 1 := by omega
    have ac2 : ab = 1 ∨ ab = 2 := by omega
    rcases ac2 with e|e
    · have choice : ad + bc + bd + de = 1 := by omega
      clear h1 h4
      omega
    exact Or.inr (Or.inl ⟨e,ac1⟩)
  clear h1 h2 h3 h4 h5 h6 lead second
  rcases cases with q0 | ⟨q0,q1⟩ | ⟨q0,q1⟩ | ⟨q0,q1,q2⟩ | ⟨q0,q1,q2⟩ | ⟨q0,q1,q2⟩ | ⟨q0,q1,q2⟩
  · left
    have zz : ac + ad + ae + bc + bd + be + cd + ce + de = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]
  · right; left
    have zz : ad + ae + bc + bd + be + cd + ce + de = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]
  · right; right; left
    have zz : ac + ad + ae + bc + bd + be + ce + de = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]
  · right; right; right; left
    have zz : ae + bc + bd + be + cd + ce + de = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]
  · right; right; right; right; left
    have zz : ad + ae + bd + be + cd + ce + de = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]
  · right; right; right; right; right; left
    have zz : ad + ae + bc + be + cd + ce + de = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]
  · right; right; right; right; right; right
    have zz : ad + ae + bc + bd + be + cd + ce = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]

end Stars15.Wide
