module

public import Lemma029.Rows

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
variable (rule : Rule)
variable {R : Rel A} {S : Rel B} {r s : ℝ}

def balanced (rule : Rule) (A B : Type) [Fintype A] [Fintype B] (n : ℕ) (r s : ℝ) : Prop :=
  2*(Fintype.card A:ℝ) * Fintype.card B = rule.val n*r*s

def profile (n : ℕ) (A B : Type) [Fintype B] (r : ℝ) : V n A B → ℝ :=
  extend A B (fun _ => -(Fintype.card B:ℝ)) (fun _ => r)

theorem profileZero (hn : 5≤n) (F : Good R r) (H : Good S s) (bal : balanced rule A B n r s) :
    Nut19.InAdjKernel (graph rule n F H) (profile n A B r) := by
  intro v
  change row (graph rule n F H).Adj (profile n A B r) v = 0
  rcases v with ⟨i,a⟩|⟨p,b⟩
  · rw [profile,pointEq rule,starConst,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  · rw [profile,pairEq rule,endsConst,constRow (rule.good hn).reg]
    unfold balanced at bal
    linear_combination -bal

theorem degreeBound [Nonempty A] (F : Good R r) : r ≤ (Fintype.card A : ℝ) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  calc
    r = row R (fun _ => 1) a := (F.reg a).symm
    _ ≤ ∑ _ : A, (1:ℝ) := sum_le_sum (fun _ _ => by split <;> norm_num)
    _ = _ := by simp

theorem pointFlat (hn : 5≤n) (M T : ℝ) (cap : r*s ≤ M*T)
    (pr : 0 < r) (ps : 0 < s) (x : Fin n → ℝ) (y : Pair n → ℝ)
    (u : ∀ i, r*((∑ j, x j)-x i) + T * starSum y i = 0)
    (v : ∀ p, s * row rule.link y p + M * ends x p = 0) (i j : Fin n) :
    x i = x j := by
  have w (k : Fin n) : s*starSum (row rule.link y) k +
      M*((n-2:ℝ)*x k + ∑ l, x l) = 0 := by
    have e := congrArg (fun g => starSum g k) (show
      (fun p => s * row rule.link y p + M * ends x p) = (fun _ => 0) from funext v)
    rw [starLinear,starEnds,starConst,mul_zero] at e
    exact e
  have c : 0 < T*M*(n-2:ℝ)+s*rule.slope n*r := by
    have v : (5:ℝ) ≤ n := by exact_mod_cast hn
    have good := mul_pos pr ps
    have lower : 0 < M*T := lt_of_lt_of_le good cap
    cases rule
    · simp only [Rule.slope]
      linarith only [mul_pos lower (show (0:ℝ)<n-2 by linarith),
        mul_pos good (show (0:ℝ)<n-4 by linarith)]
    · simp only [Rule.slope]
      linarith only [lower,mul_nonneg (sub_nonneg.mpr cap) (show (0:ℝ)≤n-3 by linarith)]
  apply mul_left_cancel₀ c.ne'
  linear_combination T*(w i - w j) - s*rule.slope n*(u i - u j) - T*s*(rule.delta y i j)

theorem constantPair (hn : 5≤n) (ps : 0 < s) (M c : ℝ) (y : Pair n → ℝ)
    (v : ∀ p, s * row rule.link y p + M * ends (fun _ => c) p = 0)
    (p q : Pair n) : y p = y q := by
  have u := rule.good hn
  have e (k : Pair n) : row rule.link y k =
      row rule.link (fun _ => row rule.link y p / rule.val n) k := by
    rw [constRow u.reg,mul_div_cancel₀ _ u.pos.ne']
    have a := v k; have b := v p
    rw [endsConst] at a b
    exact mul_left_cancel₀ ps.ne' (add_right_cancel (a.trans b.symm))
  exact (eqRow u.inj e p).trans (eqRow u.inj e q).symm

theorem uniqueProfile [Nonempty A] [Nonempty B] (hn : 5≤n) (F : Good R r) (H : Good S s)
    (f : V n A B → ℝ) (h : Nut19.InAdjKernel (graph rule n F H) f) :
    ∃ c : ℝ, ∀ z, f z = c * profile n A B r z := by
  obtain ⟨x,y,rfl⟩ := flatten rule hn F H f h
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  have pt (i : Fin n) := (pointEq rule F H x y i a).symm.trans (h (.inl (i,a)))
  have pa (p : Pair n) := (pairEq rule F H x y p b).symm.trans (h (.inr (p,b)))
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let p := edge i j (by intro e; have := congrArg Fin.val e; simp [i,j] at this)
  have fx : x = fun _ => x i :=
    funext (fun l => pointFlat rule hn _ _
      (mul_le_mul (degreeBound F) (degreeBound H) H.pos.le (by positivity))
      F.pos H.pos x y pt pa l i)
  rw [fx] at pa
  have fy : y = fun _ => y p := funext (fun q => constantPair rule hn H.pos _ _ y pa q p)
  have d := pt i
  rw [fx,fy,starConst,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at d
  have hv : (5:ℝ) ≤ n := by exact_mod_cast hn
  have e : r*x i+(Fintype.card B:ℝ)*y p=0 := by
    apply mul_left_cancel₀ (show (n-1:ℝ) ≠ 0 by linarith)
    linear_combination d
  refine ⟨y p / r,?_⟩
  rw [fx,fy]
  rintro (⟨k,u⟩|⟨q,v⟩)
  · change x i = y p / r * -(Fintype.card B:ℝ)
    rw [div_mul_eq_mul_div,eq_div_iff F.pos.ne']
    linarith
  · exact (div_mul_cancel₀ (y p) F.pos.ne').symm

theorem nut [Nonempty A] [Nonempty B] (hn : 5≤n)
    (F : Good R r) (H : Good S s) (bal : balanced rule A B n r s) :
    Nut19.IsNut (graph rule n F H) := by
  have a : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  refine ⟨inferInstance,profile n A B r,?_,?_⟩
  · rintro (⟨i,u⟩|⟨p,v⟩)
    · change -(Fintype.card B:ℝ) ≠ 0
      exact neg_ne_zero.mpr (by positivity)
    · exact F.pos.ne'
  · intro f
    refine ⟨uniqueProfile rule hn F H f,?_⟩
    rintro ⟨c,h⟩ v
    change row (graph rule n F H).Adj f v = 0
    rw [funext h,factor]
    exact mul_eq_zero_of_right c (profileZero rule hn F H bal v)


/-- The balance condition is necessary even for a single nonzero null vector. -/
theorem kernelTest [Nonempty A] [Nonempty B] (hn : 5 ≤ n)
    (F : Good R r) (H : Good S s) :
    (∃ f, Nut19.InAdjKernel (graph rule n F H) f ∧ ∃ w, f w ≠ 0) ↔
      balanced rule A B n r s := by
  constructor
  · rintro ⟨f,h,w,hw⟩
    obtain ⟨c,form⟩ := uniqueProfile rule hn F H f h
    have hc : c ≠ 0 := by
      intro eq
      exact hw (by rw [form,eq,zero_mul])
    obtain ⟨b⟩ := ‹Nonempty B›
    let p : Pair n := edge ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
    have atp := h (.inr (p,b))
    change row (graph rule n F H).Adj f _ = 0 at atp
    rw [funext form,factor] at atp
    have z := (mul_eq_zero.mp atp).resolve_left hc
    rw [profile,pairEq rule,endsConst,constRow (rule.good hn).reg] at z
    unfold balanced
    linear_combination -z
  · intro bal
    obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨_,profileZero rule hn F H bal,.inl (⟨0,by omega⟩,a),?_⟩
    change -(Fintype.card B:ℝ) ≠ 0
    exact neg_ne_zero.mpr (by positivity)

end NutInc
