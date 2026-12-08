module

public import Petersen016.Proof.CharacterDefs

@[expose] public section

namespace PetersenGap.Character

private abbrev InnerI (n k : ℤ) : Prop :=
  ∃ q : ℤ, Separated n q ∧ Separated n (k*q) ∧ Separated n (3*q)

private abbrev OuterI (n k : ℤ) : Prop :=
  ∃ q : ℤ, Separated n q ∧ Separated n (k*q) ∧ Separated n (3*k*q)

private theorem inner_of_middle {n k q : ℤ}
    (hql : 4*n ≤ 9*q) (hqu : 9*q ≤ 5*n) (hkq : Separated n (k*q)) :
    InnerI n k := by
  refine ⟨q, ⟨0, ?_, ?_⟩, hkq, ⟨1, ?_, ?_⟩⟩ <;> omega

private theorem outer_of_middle {n k q t : ℤ}
    (hql : n ≤ 3*q) (hqu : 3*q ≤ 2*n)
    (hkl : 4*n ≤ 9*(k*q - t*n)) (hku : 9*(k*q - t*n) ≤ 5*n) :
    OuterI n k := by
  refine ⟨q, ⟨0, by simpa using hql, by simpa using hqu⟩, ⟨t, ?_, ?_⟩,
    ⟨3*t+1, ?_, ?_⟩⟩
  · linarith
  · linarith
  · nlinarith
  · nlinarith

private theorem round_up (d b : ℤ) (hd : 0 < d) :
    ∃ q : ℤ, b ≤ d*q ∧ d*q < b+d := by
  let t := -b/d
  have h := Int.emod_add_mul_ediv (-b) d
  have hl := Int.emod_nonneg (-b) (ne_of_gt hd)
  have hu := Int.emod_lt_of_pos (-b) hd
  change (-b) % d + d*t = -b at h
  refine ⟨-t, ?_, ?_⟩ <;> simp only [mul_neg] <;> omega

private theorem inner_odd_step {n k : ℤ} (hn : 90 ≤ n) (hk : 0 ≤ k)
    (hko : k % 2 = 1) (hclose : n % 2 = 0 ∨ 3*k ≤ n) :
    InnerI n k := by
  let q := n/2
  let u := k/2
  let r := n%2
  have hq : n = 2*q+r := by dsimp [q,r]; omega
  have hu : k = 2*u+1 := by dsimp [u]; omega
  have hr : r = 0 ∨ r = 1 := by dsimp [r]; omega
  have hkr : 0 ≤ k*r ∧ 3*(k*r) ≤ n := by
    rcases hr with hr | hr
    · simp [hr]; omega
    · have hfar : 3*k ≤ n := hclose.resolve_left (by simpa [r] using show r ≠ 0 by omega)
      simpa [hr] using And.intro hk hfar
  have he : 2*(k*q-u*n) = n-k*r := by
    calc
      _ = k*(n-r) - (2*u)*n := by linear_combination -k*hq
      _ = _ := by linear_combination n*hu
  apply inner_of_middle (q := q)
  · omega
  · omega
  · exact ⟨u, by omega, by omega⟩

theorem inner_far {n k : ℕ} (hn : 90 ≤ n) (hk : 12 ≤ k) (hfar : 3*k ≤ n) :
    Inner n k := by
  change InnerI (n:ℤ) (k:ℤ)
  have hn' : (90:ℤ) ≤ n := by exact_mod_cast hn
  have hk' : (12:ℤ) ≤ k := by exact_mod_cast hk
  have hfar' : 3*(k:ℤ) ≤ n := by exact_mod_cast hfar
  generalize (n:ℤ) = N at *
  generalize (k:ℤ) = K at *
  by_cases hko : K % 2 = 1
  · exact inner_odd_step hn' (by omega) hko (Or.inr hfar')
  let u := K/2
  have hu : K = 2*u := by dsimp [u]; omega
  obtain ⟨q,hql,hqu⟩ := round_up (6*K) (3*K*N+2*N) (by omega)
  let r := 2*q-N
  have hrl : 2*N ≤ 3*K*r := by dsimp [r]; nlinarith
  have hru : 3*K*r ≤ 4*N := by dsimp [r]; nlinarith
  have hr0 : 0 ≤ r := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3*K by omega) h.le
    omega
  have hr9 : 9*r ≤ N := by
    have hh := mul_le_mul_of_nonneg_right (show 36 ≤ 3*K by omega) hr0
    omega
  have he : 3*(K*q-u*N)*2 = 3*K*r := by
    dsimp [r]
    linear_combination 3*N*hu
  apply inner_of_middle (q := q)
  · dsimp [r] at hr0
    omega
  · dsimp [r] at hr9
    omega
  · exact ⟨u, by omega, by omega⟩

theorem inner_even_order {n k : ℕ} (hn : 90 ≤ n) (hk : 12 ≤ k) (hlt : 2*k < n)
    (hnEven : Even n) : Inner n k := by
  by_cases hfar : 3*k ≤ n
  · exact inner_far hn hk hfar
  rcases hnEven with ⟨v,hv⟩
  change InnerI (n:ℤ) (k:ℤ)
  have hn' : (90:ℤ) ≤ n := by exact_mod_cast hn
  have hlt' : 2*(k:ℤ) < n := by exact_mod_cast hlt
  have hnear : (n:ℤ) < 3*(k:ℤ) := by exact_mod_cast (Nat.lt_of_not_ge hfar)
  have hv' : (n:ℤ) = 2*(v:ℤ) := by exact_mod_cast (show n = 2*v by omega)
  generalize (n:ℤ) = N at *
  generalize (k:ℤ) = K at *
  by_cases hko : K % 2 = 1
  · exact inner_odd_step hn' (by omega) hko (Or.inl (by omega))
  let u := K/2
  let q := (v:ℤ)+1
  have hu : K = 2*u := by dsimp [u]; omega
  have he : K*q-u*N = K := by
    dsimp [q]
    linear_combination (v:ℤ)*hu - u*hv'
  apply inner_of_middle (q := q)
  · dsimp [q]; omega
  · dsimp [q]; omega
  · exact ⟨u, by omega, by omega⟩

private theorem outer_three_above {n k : ℤ} (hn : 90 ≤ n) (hs : n = 2*k+3) :
    OuterI n k := by
  obtain ⟨m,hml,hmu⟩ := round_up 6 n (by decide)
  let q := 2*m
  have he : k*q-(m-1)*n = n-3*m := by
    dsimp [q]
    linear_combination -m*hs
  apply outer_of_middle (q := q) (t := m-1)
  · dsimp [q]; omega
  · dsimp [q]; omega
  · rw [he]; omega
  · rw [he]; omega

private theorem inner_near_odd {n k : ℤ} (hn : 90 ≤ n) (hno : n % 2 = 1)
    (hnear : n < 3*k) (hs : 5 ≤ n-2*k) : InnerI n k := by
  let s := n-2*k
  let a : ℤ := if k % 2 = 0 then 3 else 1
  have hs5 : 5 ≤ s := hs
  have hs3 : 3*s < n := by dsimp [s]; omega
  obtain ⟨m,hml,hmu⟩ := round_up (12*s) (n-3*s*a) (by omega)
  let r := a+4*m
  let q := (n+r)/2
  let u := k/2+m
  have hrl : n ≤ 3*s*r := by dsimp [r]; nlinarith only [hml]
  have hru : 3*s*r < n+12*s := by dsimp [r]; nlinarith only [hmu]
  have hr0 : 0 ≤ r := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3*s by omega) h.le
    omega
  have hr9 : 9*r ≤ n := by
    have hsn := mul_le_mul_of_nonneg_right hn (show 0 ≤ s-3 by omega)
    have hl : 36*s ≤ n*(s-3) := by nlinarith only [hsn, hs5]
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h.le (show 0 ≤ 3*s by omega)
    nlinarith only [hru, hl, hh]
  have hq : 2*q = n+r := by
    have ha : a=1 ∨ a=3 := by dsimp [a]; split <;> omega
    dsimp [q,r]
    omega
  have hu : 2*k+r = 4*u+3 := by
    dsimp [r,u,a]
    split <;> omega
  have he : 4*(k*q-u*n) = 3*n-s*r := by
    have hs' : s = n-2*k := rfl
    linear_combination (2*k)*hq + n*hu + r*hs'
  have hsr : 3*s*r ≤ 5*n := by omega
  have he3 : 12*(k*q-u*n) = 9*n-3*s*r := by linear_combination 3*he
  apply inner_of_middle (q := q)
  · omega
  · omega
  · refine ⟨u, ?_, ?_⟩ <;> omega

/-- Except on the closest odd diagonal, one character construction covers every
large order and step. -/
theorem large_order {n k : ℕ} (hn : 90 ≤ n) (hk : 12 ≤ k) (hlt : 2*k < n)
    (hgap : n ≠ 2*k+1) : Outer n k ∨ Inner n k := by
  by_cases hfar : 3*k ≤ n
  · exact Or.inr (inner_far hn hk hfar)
  by_cases hEven : Even n
  · exact Or.inr (inner_even_order hn hk hlt hEven)
  change OuterI (n:ℤ) (k:ℤ) ∨ InnerI (n:ℤ) (k:ℤ)
  have hn' : (90:ℤ) ≤ n := by exact_mod_cast hn
  have hnear : (n:ℤ) < 3*(k:ℤ) := by exact_mod_cast (Nat.lt_of_not_ge hfar)
  have hno : (n:ℤ) % 2 = 1 := by
    rw [Nat.even_iff] at hEven
    exact_mod_cast (show n % 2 = 1 by omega)
  have hlt' : 2*(k:ℤ) < n := by exact_mod_cast hlt
  have hgap' : (n:ℤ) ≠ 2*(k:ℤ)+1 := by exact_mod_cast hgap
  by_cases hthree : (n:ℤ) = 2*(k:ℤ)+3
  · exact Or.inl (outer_three_above hn' hthree)
  exact Or.inr (inner_near_odd hn' hno hnear (by omega))

end PetersenGap.Character


