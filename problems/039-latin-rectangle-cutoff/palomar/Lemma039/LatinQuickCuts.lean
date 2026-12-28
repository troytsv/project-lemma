module

public import Lemma039.LatinQuickSample
public import Lemma039.LatinQuickTail

@[expose] public section

/-! One common vector of keys. The prefix event ranges over all rows and
all cuts, including the empty and the full prefix. -/
open Finset LatinGrid
noncomputable section
namespace LatinQuick

variable {N k s d j : ℕ}

def bitAt (P : Layout k N) (s : ℕ) (i : Fin k) (u : ℕ) (z key : Fin N) : ℕ :=
  if (P i z).val < u then bit s key else 0

theorem total_cut (P : Layout k N) (s : ℕ) (i : Fin k) (u : ℕ) (g : Keys N) :
    ntotal (bitAt P s i u) g =
    ((sample s g).filter (fun z => (P i z).val < u)).card := by
  have e : ((sample s g).filter (fun z => (P i z).val < u)).card =
      ∑ z ∈ sample s g, if (P i z).val < u then (1:ℕ) else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [e]
  unfold ntotal sample
  rw [sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : (g z).val < s <;> by_cases a : (P i z).val < u <;> simp [bitAt,bit,a,h]

variable [NeZero N]

theorem avg_cut (P : Layout k N) (hs : s ≤ N) (i : Fin k) (u : ℕ) (hu : u ≤ N) :
    avg (fun g : Keys N => (ntotal (bitAt P s i u) g:ℚ)) = (s:ℚ)/N*u := by
  let f (z : Fin N) : ℚ := bit u (P i z)
  have eq (g : Keys N) : (ntotal (bitAt P s i u) g:ℚ) = ∑ z ∈ sample s g, f z := by
    rw [total_cut]
    have hf (z : Fin N) : f z = if (P i z).val < u then 1 else 0 := by
      simp [f,bit,apply_ite]
    simp only [hf,sum_boole]
  simp_rw [eq]
  rw [sample_mean hs]
  apply congrArg ((s:ℚ)/N * ·)
  have h := bit_mean hu
  rw [avg,Fintype.card_fin,div_left_inj₀ (by exact_mod_cast (NeZero.ne N) : (N:ℚ) ≠ 0)] at h
  exact (Equiv.sum_comp (P i) (fun x => (bit u x:ℚ))).trans h

theorem odd_cut (P : Layout k N) (hs : s ≤ N) (hd : 0 < d) (hsd : s ≤ d^2)
    (i : Fin k) (u : Fin (N+1)) (j : ℕ) :
    odds (fun g : Keys N =>
       (d:ℚ)*(20+j) < |discrepancy P s (sample s g) i u.val|) ≤ 2/(2:ℚ)^j := by
  have hu : u.val ≤ N := Nat.le_of_lt_succ u.isLt
  have hmean := avg_cut P hs i u.val hu
  have hb (z key : Fin N) : bitAt P s i u.val z key ≤ 1 := by
    unfold bitAt bit
    split
    · split <;> decide
    · decide
  have ha : avg (fun g : Keys N => (ntotal (bitAt P s i u.val) g:ℚ)) ≤ (d:ℚ)^2 := by
    rw [hmean]
    have hx : (u.val:ℚ) ≤ N := by exact_mod_cast hu
    calc
      _ ≤ (s:ℚ)/N * N := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (s:ℚ) := div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne N)
      _ ≤ (d:ℚ)^2 := by exact_mod_cast hsd
  have a := tail j (bitAt P s i u.val) hd hb ha
  rw [hmean] at a
  simp only [total_cut] at a
  exact a

theorem odds_bad (P : Layout k N) (hs : s ≤ N) (hd : 0 < d) (hsd : s ≤ d^2)
    (hj : 16*k*(N+1) ≤ 2^j) :
    odds (Bad P s d j) ≤ 1/8 := by
  let test (i : Fin k) (u : Fin (N+1)) (g : Keys N) :=
    (d:ℚ)*(20+j) < |discrepancy P s (sample s g) i u.val|
  have u (i : Fin k) := odds_any (test i) (fun v => odd_cut P hs hd hsd i v j)
  have m := odds_any (fun i g => ∃ v, test i v g) u
  refine m.trans ?_
  rw [Fintype.card_fin,Fintype.card_fin,← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by norm_num)]
  have w : 16*(k:ℚ)*(N+1) ≤ 2^j := by exact_mod_cast hj
  push_cast
  linarith only [w]

end LatinQuick
end
