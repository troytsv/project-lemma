module

public import Lemma039.Distribution
public import Lemma039.Residues

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

theorem cast_gcd (m a c : ℕ) :
    ∃ i j : ZMod m, (a.gcd c : ZMod m) = (a:ZMod m)*i + (c:ZMod m)*j := by
  have h := congrArg (fun x : ℤ => (x : ZMod m)) (Nat.gcd_eq_gcd_ab a c)
  push_cast at h
  exact ⟨_,_,h⟩

theorem bezout_vec (m a c : ℕ) :
    ∃ v : H m, dot v (res m (a,c)) = (content m (a,c) : ZMod m) := by
  obtain ⟨i,j,h⟩ := cast_gcd m a c
  obtain ⟨u,w,g⟩ := cast_gcd m (a.gcd c) m
  refine ⟨(i*u,j*u),?_⟩
  simp only [res, dot, content]
  rw [g, ZMod.natCast_self, h]
  ring

theorem content_dvd (m a c x y : ℕ) : content m (a,c) ∣ a*x + c*y := by
  have h : content m (a,c) ∣ a.gcd c := Nat.gcd_dvd_left _ _
  exact dvd_add (dvd_mul_of_dvd_left (dvd_trans h (Nat.gcd_dvd_left _ _)) _)
    (dvd_mul_of_dvd_left (dvd_trans h (Nat.gcd_dvd_right _ _)) _)

def shift {m : ℕ} (v : H m) (j : ℕ) : H m := (v.1*j, v.2*j)

variable {m : ℕ} [NeZero m]

theorem translated_dot {a c g : ℕ} {v : H m}
    (hv : dot v (res m (a,c)) = (g : ZMod m)) (b : H m) (j : ℕ) :
    dot (b + shift v j) (res m (a,c)) =
    ((a*b.1.val+c*b.2.val+g*j : ℕ) : ZMod m) := by
  rw [Nat.cast_add, Nat.cast_mul g, ← hv]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, dot, res, shift,
    Prod.fst_add, Prod.snd_add]
  ring

theorem translated_grid {a c g h : ℕ} {v : H m}
    (hv : dot v (res m (a,c)) = (g : ZMod m))
    (hg : 0 < g) (hh : 0 < h) (hm : g*h = m)
    (b : H m) (hb : g ∣ a*b.1.val+c*b.2.val) :
    (∑ j ∈ range h, beta (theta (b + shift v j) (res m (a,c)))) = (1/6:ℝ)/h := by
  obtain ⟨k,hk⟩ := hb
  have gn : (g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hn : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  calc
    _ = ∑ j ∈ range h, beta ((k:ℝ)/h + (j:ℝ)/h) := by
      apply sum_congr rfl
      intro j _
      rw [theta,translated_dot hv,← (arg_nat m _).beta_eq,hk]
      congr 1
      rw [← hm, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      field_simp
    _ = beta (h*((k:ℝ)/h))/h := beta_grid hh _
    _ = _ := by
      rw [mul_div_cancel₀ _ hn, ← zero_add (k:ℝ), beta_add_nat, beta_zero]

theorem whole_residues (m : ℕ) [NeZero m] (a c : ℕ) :
    ∑ b : H m, beta (theta b (res m (a,c))) = (content m (a,c):ℝ)^2/6 := by
  let g := content m (a,c)
  let h := m/g
  have hm : 0 < m := NeZero.pos m
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hm
  have hm' : g*h = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right _ _)) hg
  obtain ⟨v,hv⟩ := bezout_vec m a c
  let F (b : H m) := beta (theta b (res m (a,c)))
  have hs (j : ℕ) : ∑ b : H m, F (b + shift v j) = ∑ b : H m, F b :=
    Equiv.sum_comp (Equiv.addRight (shift v j)) F
  have hsum : (h:ℝ) * ∑ b : H m, F b = (m:ℝ)^2 * ((1/6:ℝ)/h) := by
    calc
      _ = ∑ _ ∈ range h, ∑ b : H m, F b := by rw [sum_const, card_range, nsmul_eq_mul]
      _ = ∑ j ∈ range h, ∑ b : H m, F (b + shift v j) :=
        sum_congr rfl fun j _ => (hs j).symm
      _ = ∑ _ : H m, (1/6:ℝ)/h := by
        rw [sum_comm]
        exact sum_congr rfl fun b _ =>
          translated_grid hv hg hh hm' b (content_dvd _ _ _ _ _)
      _ = _ := by rw [sum_const, card_univ, card_H, nsmul_eq_mul, Nat.cast_pow]
  have hn : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  change ∑ b : H m, F b = (g:ℝ)^2/6
  apply mul_left_cancel₀ hn
  rw [hsum, ← hm', Nat.cast_mul]
  field_simp

theorem whole_box (m : ℕ) (hm : 0 < m) (a c : ℕ) :
    ∑ b ∈ box m, beta (angleN m a c b) = (content m (a,c):ℝ)^2/6 := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [← whole_residues m a c, ← box_sum (fun b => beta (theta b (res m (a,c))))]
  exact sum_congr rfl fun b _ => (angleN_theta m a c b).beta_eq

end LatinPhase
end
