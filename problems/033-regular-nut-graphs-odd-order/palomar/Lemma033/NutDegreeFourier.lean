module

public import Lemma033.NutDegreeBoards
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

@[expose] public section

section
/-! Simultaneously square the roots in a rational relation at odd order. -/
namespace NutDensity
noncomputable section
open Finset Polynomial

variable {n : ℕ} {z w : ℂ}

theorem odd_sq_inj (o : Odd n) (hz : z^n=1) (hw : w^n=1) (e : z^2 = w^2) : z = w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact h
  rw [h,o.neg_pow,hw] at hz
  norm_num at hz

theorem norm_unit (hn : n ≠ 0) (hz : z^n=1) : ‖z‖=1 := by
  apply pow_left_inj₀ (norm_nonneg z) zero_le_one hn |>.mp
  rw [← norm_pow,hz,norm_one,one_pow]

theorem square_unit (hz : z^n=1) : (z^2)^n=1 := by rw [pow_right_comm,hz,one_pow]

theorem unit_square_re (h : ‖z‖ = 1) : (z^2).re = 2*z.re^2 - 1 := by
  have e := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply,h] at e
  rw [sq,Complex.mul_re]
  linarith

theorem unit_re_eq (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (e : z.re = w.re) : z=w ∨ z=w⁻¹ := by
  have a := Complex.normSq_eq_norm_sq z
  have b := Complex.normSq_eq_norm_sq w
  rw [Complex.normSq_apply,hz,e] at a
  rw [Complex.normSq_apply,hw] at b
  rw [Complex.inv_eq_conj hw]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show z.im^2=w.im^2 by linarith) with h|h
  · exact .inl (Complex.ext e h)
  · exact .inr (Complex.ext e h)

theorem unit_square_re_eq (o : Odd n) (hz : z^n=1) (hw : w^n=1) (e : z.re^2 = w.re^2) :
    z=w ∨ z=w⁻¹ := by
  have h := o.pos.ne'
  have a := norm_unit h hz
  have b := norm_unit h hw
  have c := unit_re_eq (norm_unit h (square_unit hz)) (norm_unit h (square_unit hw))
    (by rw [unit_square_re a,unit_square_re b,e])
  rcases c with c|c
  · exact .inl (odd_sq_inj o hz hw c)
  · exact .inr (odd_sq_inj o hz (by rw [inv_pow,hw,inv_one]) (by rw [inv_pow,c]))

def Pair (ζ x y : ℂ) : Prop :=
  ∃ P : ℚ[X], aeval ζ P = x ∧ aeval (ζ^2) P = y

namespace Pair
variable {ζ x y v u : ℂ}

theorem add (h : Pair ζ x y) (g : Pair ζ v u) : Pair ζ (x+v) (y+u) := by
  obtain ⟨P,rfl,rfl⟩ := h
  obtain ⟨Q,rfl,rfl⟩ := g
  exact ⟨P+Q,map_add ..,map_add ..⟩

theorem mul (h : Pair ζ x y) (g : Pair ζ v u) : Pair ζ (x*v) (y*u) := by
  obtain ⟨P,rfl,rfl⟩ := h
  obtain ⟨Q,rfl,rfl⟩ := g
  exact ⟨P*Q,map_mul ..,map_mul ..⟩

theorem nat (k : ℕ) : Pair ζ k k := ⟨k,map_natCast ..,map_natCast ..⟩

theorem sum {X : Type} {S : Finset X} {f g : X → ℂ} (h : ∀ i ∈ S, Pair ζ (f i) (g i)) :
    Pair ζ (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem root [NeZero n] (h : IsPrimitiveRoot ζ n) (hz : z^n=1) : Pair ζ z (z^2) := by
  obtain ⟨i,_,rfl⟩ := h.eq_pow_of_pow_eq_one hz
  exact ⟨X^i,by simp,by simp [pow_right_comm ζ 2 i]⟩

theorem twice [NeZero n] (h : IsPrimitiveRoot ζ n) (hz : z^n=1) :
    Pair ζ (↑(2*z.re : ℝ)) (↑(2*(z^2).re : ℝ)) := by
  have g := (root h hz).add (root (z:=z⁻¹) h (by rw [inv_pow,hz,inv_one]))
  rw [inv_pow,Complex.inv_eq_conj (norm_unit (NeZero.ne _) hz),
    Complex.inv_eq_conj (norm_unit (NeZero.ne _) (square_unit hz)),
    Complex.add_conj,Complex.add_conj] at g
  exact g

theorem agree [NeZero n] (o : Odd n) (h : IsPrimitiveRoot ζ n)
    (a : Pair ζ x y) (b : Pair ζ v u) (e : x=v) : y=u := by
  obtain ⟨P,rfl,rfl⟩ := a
  obtain ⟨Q,rfl,rfl⟩ := b
  have d := minpoly.dvd ℚ ζ (show aeval ζ (P-Q) = 0 by rw [map_sub,e,sub_self])
  have ir := cyclotomic.irreducible_rat (NeZero.pos n)
  rw [← h.minpoly_eq_cyclotomic_of_irreducible ir,
    (h.pow_of_coprime 2 (Nat.coprime_two_left.mpr o)).minpoly_eq_cyclotomic_of_irreducible ir] at d
  simpa only [map_sub,sub_eq_zero] using aeval_eq_zero_of_dvd_aeval_eq_zero d
    (minpoly.aeval ℚ (ζ^2))

end Pair

variable {X : Type} {S : Finset X} {f : X → ℂ} {b c : ℂ}

def resonance (S : Finset X) (f : X → ℂ) (b c : ℂ) :=
  (∑ u ∈ S, (f u).re) * b.re = (S.card:ℝ) * c.re^2

theorem resonance.square (h : resonance S f b c) (o : Odd n)
    (hf : ∀ i ∈ S, f i ^ n=1) (hb : b^n=1) (hc : c^n=1) :
    resonance S (fun i => (f i)^2) (b^2) (c^2) := by
  let : NeZero n := ⟨o.pos.ne'⟩
  have p := Complex.isPrimitiveRoot_exp n o.pos.ne'
  have lhs := (Pair.sum fun i hi => Pair.twice p (hf i hi)).mul (Pair.twice p hb)
  have rhs := (Pair.nat S.card).mul ((Pair.twice p hc).mul (Pair.twice p hc))
  simp only [← Complex.ofReal_sum,← Complex.ofReal_mul,← Complex.ofReal_natCast,← mul_sum] at lhs rhs
  have key := Pair.agree o p lhs rhs
  simp only [Complex.ofReal_inj] at key
  unfold resonance at h ⊢
  linarith [key (by linarith)]

end
end NutDensity
end

section
/-! An odd-order phase identity with an average on one side. -/
noncomputable section
open Finset Polynomial
namespace NutDensity
variable {X : Type} {S : Finset X} {f : X → ℂ} {b c : ℂ} {n : ℕ}

private theorem negative_iterate (o : Odd n) (hb : b^n=1) (ne : b ≠ 1) :
    ∃ i : ℕ, ((b^(2^i : ℕ))^2).re < 0 := by
  classical
  let T := (nthRootsFinset n (1 : ℂ)).filter (fun w => ∃ i : ℕ, b^(2^i : ℕ) = w)
  have mem (i : ℕ) : b^(2^i : ℕ) ∈ T := mem_filter.mpr
    ⟨(mem_nthRootsFinset o.pos _).mpr (by rw [pow_right_comm,hb,one_pow]),i,rfl⟩
  have diff (i : ℕ) : b^(2^i : ℕ) ≠ 1 := by
    induction i with
    | zero => simpa using ne
    | succ i ih =>
      rw [pow_succ,pow_mul]
      exact fun e => ih (odd_sq_inj o (by rw [pow_right_comm,hb,one_pow]) (one_pow _)
        (e.trans (one_pow _).symm))
  obtain ⟨w,hw,g⟩ := exists_min_image T (fun z => (z^2).re) ⟨_,mem 0⟩
  obtain ⟨i,rfl⟩ := (mem_filter.mp hw).2
  refine ⟨i,?_⟩
  have low := g _ (mem (i+1))
  rw [pow_succ (2:ℕ) i,pow_mul] at low
  have p : (b^(2^i : ℕ))^n = 1 := by rw [pow_right_comm,hb,one_pow]
  have a := norm_unit o.pos.ne' (square_unit p)
  have lt : ((b^(2^i : ℕ))^2).re < 1 := by
    apply lt_of_le_of_ne ((Complex.re_le_norm _).trans_eq a)
    intro e
    have h := unit_re_eq a (norm_one) e
    exact diff (i+1) (by rw [pow_succ,pow_mul]; simpa only [inv_one, or_self] using h)
  rw [unit_square_re a] at low
  by_contra! pos
  nlinarith

private theorem tight (o : Odd n) (hf : ∀ i ∈ S, f i ^ n = 1)
    (hb : b^n=1) (hc : c^n=1) (s : S.Nonempty) (h : resonance S f b c)
    (neg : (b^2).re < 0) :
    (∀ i ∈ S, (f i).re = b.re) ∧ c.re^2 = b.re^2 := by
  let M := (S.card:ℝ)
  let a := (∑ i ∈ S, (f i).re) / M
  let V := ∑ i ∈ S, ((f i).re-a)^2
  have hp : 0 < M := by unfold M; exact_mod_cast card_pos.mpr s
  have hm : ∑ i ∈ S, (f i).re = a*M := (div_mul_cancel₀ _ hp.ne').symm
  have ab : c.re^2 = a*b.re := by
    apply mul_left_cancel₀ hp.ne'
    change (∑ i ∈ S, (f i).re) * b.re = M * c.re^2 at h
    rw [hm] at h
    linarith
  have v : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have id : ∑ i ∈ S, ((f i)^2).re = 2*V + M*(2*a^2-1) := by
    trans ∑ i ∈ S, (2*((f i).re-a)^2 + 4*a*(f i).re - (2*a^2+1))
    · exact sum_congr rfl fun i hi => by rw [unit_square_re (norm_unit o.pos.ne' (hf i hi))]; ring
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,hm,sum_const,nsmul_eq_mul]
    unfold V M
    ring
  have h₂ := h.square o hf hb hc
  unfold resonance at h₂
  rw [id,unit_square_re (norm_unit o.pos.ne' hc),ab] at h₂
  have e : V * (b^2).re = M*(a-b.re)^2 := by
    rw [unit_square_re (norm_unit o.pos.ne' hb)] at h₂ ⊢
    change (2*V + M*(2*a^2-1)) * (2*b.re^2-1) = M*(2*(a*b.re)-1)^2 at h₂
    linarith
  have h0 : V=0 := by
    by_contra hv
    exact (mul_neg_of_pos_of_neg (lt_of_le_of_ne v (Ne.symm hv)) neg).not_ge
      ((mul_nonneg hp.le (sq_nonneg _)).trans e.ge)
  rw [h0,zero_mul] at e
  have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_left hp.ne'))
  rw [eq] at ab
  refine ⟨fun i hi => ?_,by rw [ab,sq b.re]⟩
  have u := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ S) => sq_nonneg ((f i).re-a))).mp h0 i hi
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp u)).trans eq

/-- The mean of the real parts times Re b can equal (Re c)^2 only in the
termwise equality case. Here c is a power of b, only used at b = 1. -/
theorem phase_rigidity (o : Odd n) (hf : ∀ i ∈ S, f i ^ n = 1)
    (hb : b^n=1) (hc : c^n=1) (at1 : b=1 → c=1) (s : S.Nonempty) (h : resonance S f b c) :
    (∀ i ∈ S, f i=b ∨ f i=b⁻¹) ∧ (c=b ∨ c=b⁻¹) := by
  by_cases u : b = 1
  · have g := at1 u
    subst b c
    refine ⟨fun i hi => Or.inl ?_,Or.inl rfl⟩
    have a (j) (hj : j ∈ S) := norm_unit o.pos.ne' (hf j hj)
    have zero : ∑ j ∈ S, (1-(f j).re) = 0 := by
      simp only [resonance,Complex.one_re,mul_one,one_pow] at h
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,h,sub_self]
    have z := (sum_eq_zero_iff_of_nonneg
      (fun j hj => sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (a j hj)))).mp zero i hi
    simpa only [inv_one,or_self] using unit_re_eq (a i hi) norm_one (sub_eq_zero.mp z).symm
  obtain ⟨j,hj⟩ := negative_iterate o hb u
  clear u at1
  induction j generalizing f b c with
  | zero =>
    rw [pow_zero,pow_one] at hj
    obtain ⟨u,v⟩ := tight o hf hb hc s h hj
    exact ⟨fun i hi => unit_re_eq (norm_unit o.pos.ne' (hf i hi)) (norm_unit o.pos.ne' hb) (u i hi),
      unit_square_re_eq o hc hb v⟩
  | succ j ih =>
    rw [pow_succ' (2:ℕ) j,pow_mul] at hj
    have aux (z : ℂ) (hz : z^n=1) (e : z^2=b^2 ∨ z^2=(b^2)⁻¹) : z=b ∨ z=b⁻¹ :=
      e.imp (odd_sq_inj o hz hb)
        (fun a => odd_sq_inj o hz (by rw [inv_pow,hb,inv_one]) (by rw [inv_pow,a]))
    obtain ⟨a,d⟩ := ih (f:=fun i => (f i)^2) (fun i hi => square_unit (hf i hi))
      (square_unit hb) (square_unit hc) (h.square o hf hb hc) hj
    exact ⟨fun i hi => aux _ (hf i hi) (a i hi),aux _ hc d⟩

end NutDensity
end
end

section
/-! The arithmetical exclusion is exactly what is needed at nonzero frequencies. -/
namespace NutDensity
noncomputable section
open Finset Classical

def small (r t : ℕ) : Prop := 0 < t ∧ 2*t < r
def echo (p t : ℕ) : Prop := p ∣ t-1 ∨ p ∣ t+1
def safe (r t b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ r → echo p t → echo p b → False

variable {q r t b : ℕ} [NeZero q] [NeZero r]

def phase (i u : ZMod q) : ℂ := ZMod.stdAddChar (u*i)

theorem phase_order (i u : ZMod q) : phase i u ^ q = 1 := by
  rw [phase,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,
    AddChar.map_zero_eq_one]

theorem phase_neg (i u : ZMod q) : phase i (-u) = (phase i u)⁻¹ := by
  simp only [phase,neg_mul,AddChar.map_neg_eq_inv]

theorem phase_add (i u v : ZMod q) : phase i (u+v) = phase i u * phase i v := by
  simp only [phase,add_mul,AddChar.map_add_eq_mul]

@[simp] theorem phase_zero (u : ZMod q) : phase 0 u = 1 := by simp [phase]

theorem phase_flat {u : ZMod q} (a : phase u 1 = 1) : u = 0 := by
  apply ZMod.injective_stdAddChar
  simpa only [phase,one_mul,AddChar.map_zero_eq_one] using a

theorem phase_ne (i u : ZMod q) : phase i u ≠ 0 :=
  fun e => by have a := phase_order i u; rw [e,zero_pow (NeZero.ne q)] at a; exact zero_ne_one a

theorem phase_power (i : ZMod q) (k : ℕ) : phase i k = phase i 1 ^ k := by
  rw [phase,phase,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,one_mul]

theorem phase_real_ne (o : Odd r) (i u : ZMod r) : (phase i u).re ≠ 0 := by
  intro h
  have g := phase_order i u
  have z := Complex.add_conj (phase i u)
  rw [← Complex.inv_eq_conj (norm_unit o.pos.ne' g),h,mul_zero,Complex.ofReal_zero] at z
  rw [add_eq_zero_iff_eq_neg] at z
  have e := congrArg (· ^ r) z
  rw [g,o.neg_pow,inv_pow,g,inv_one] at e
  norm_num at e

private theorem echoed {j : ZMod r} {p : ℕ} (hp : p ∣ orderOf (phase j 1))
    (ht : 0 < t) (h : phase j t = phase j 1 ∨ phase j t = (phase j 1)⁻¹) :
    echo p t := by
  rw [phase_power] at h
  rcases h with h|h
  · apply Or.inl
    refine dvd_trans hp (orderOf_dvd_iff_pow_eq_one.mpr ?_)
    apply mul_right_cancel₀ (phase_ne j 1)
    rwa [← pow_succ,Nat.sub_add_cancel ht, one_mul]
  · exact .inr (dvd_trans hp (orderOf_dvd_iff_pow_eq_one.mpr
      (by rw [pow_succ,h,inv_mul_cancel₀ (phase_ne j 1)])))

variable [Fact q.Prime]
theorem unique_frequency (oq : Odd q) (o : Odd r) {S : Finset (ZMod q)} (big : 3 ≤ S.card)
    (ht : 0 < t) (hb : 0 < b) (hs : safe r t b) (i : ZMod q) (j : ZMod r)
    (h : resonance S (fun u => phase i u * phase j t) (phase j 1) (phase j b)) :
    i=0 ∧ j=0 := by
  have step (v : ZMod r) : phase j v ^ (q*r) = 1 := by
    rw [Nat.mul_comm,pow_mul,phase_order,one_pow]
  have u (a : ZMod q) (_ : a ∈ S) : (phase i a * phase j t) ^ (q*r) = 1 := by
    rw [mul_pow,step,pow_mul,phase_order,one_pow,one_mul]
  obtain ⟨h₁,h₂⟩ := phase_rigidity (oq.mul o) u (step 1) (step b)
    (fun v => by rw [phase_flat v,phase_zero]) (card_pos.mp (by omega)) h
  have hi : i=0 := by
    by_contra hn
    have le : S.card ≤ ({phase j 1,(phase j 1)⁻¹} : Finset ℂ).card := by
      apply card_le_card_of_injOn (fun a => phase i a * phase j t)
      · exact fun a ha => mem_insert.mpr ((h₁ a ha).imp_right mem_singleton.mpr)
      · intro a _ c _ e
        exact mul_right_cancel₀ hn (ZMod.injective_stdAddChar
          (mul_right_cancel₀ (phase_ne j t) e))
    have f := card_insert_le (phase j 1) ({(phase j 1)⁻¹} : Finset ℂ)
    rw [card_singleton] at f
    omega
  subst i
  refine ⟨rfl,?_⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  specialize h₁ a ha
  rw [phase_zero,one_mul] at h₁
  by_contra hn
  have d := orderOf_dvd_iff_pow_eq_one.mpr (phase_order j 1)
  have one : orderOf (phase j 1) ≠ 1 := by
    intro v
    exact hn (phase_flat (orderOf_eq_one_iff.mp v))
  obtain ⟨p,hp,v⟩ := Nat.exists_prime_and_dvd one
  exact hs p hp (dvd_trans v d) (echoed v ht h₁) (echoed v hb h₂)

end
end NutDensity
end

section
/-! A two-coordinate finite Fourier transform. Only the orthogonality and
translation identities are needed. -/
namespace NutDensity
noncomputable section
open Finset
abbrev Ix (q r : ℕ) := ZMod q × ZMod r

variable {q r : ℕ} [NeZero q] [NeZero r]

def wave (k x : Ix q r) : ℂ := phase k.1 x.1 * phase k.2 x.2

theorem wave_add (k x y : Ix q r) : wave k (x+y) = wave k x * wave k y := by
  simp only [wave,Prod.fst_add,Prod.snd_add,phase_add]
  ring

theorem wave_neg (k x : Ix q r) : wave k (-x) = (wave k x)⁻¹ := by
  simp only [wave,Prod.fst_neg,Prod.snd_neg,phase_neg,mul_inv]

theorem wave_norm (k x : Ix q r) : ‖wave k x‖ = 1 := by
  rw [wave,norm_mul,norm_unit (NeZero.ne q) (phase_order ..),one_mul]
  exact norm_unit (NeZero.ne r) (phase_order ..)

private theorem one_sum (a : ZMod q) :
    ∑ i, phase i a = if a=0 then (q:ℂ) else 0 := by
  split_ifs with he
  · simp [phase,he,ZMod.card]
  have h : phase a 1 * (∑ i, phase i a) = ∑ i, phase i a := by
    rw [mul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft (1 : ZMod q))
    intro i
    simp only [Equiv.coe_addLeft,phase,one_mul,mul_add,mul_one,AddChar.map_add_eq_mul]
  have e : (phase a 1-1) * (∑ i, phase i a) = 0 := by rw [sub_mul,h,one_mul,sub_self]
  exact (mul_eq_zero.mp e).resolve_left (fun g => he (phase_flat (sub_eq_zero.mp g)))

theorem orthogonal (z : Ix q r) :
    ∑ k, wave k z = if z=0 then (q:ℂ)*r else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [wave,← mul_sum,← sum_mul,one_sum]
  rcases z with ⟨a,b⟩
  by_cases h : a=0 <;> by_cases g : b=0 <;> simp [Prod.ext_iff,h,g]

def freq (k : Ix q r) (f : Ix q r → ℝ) :=
  ∑ x, wave k x * (f x : ℂ)

theorem inverse (f : Ix q r → ℝ) (x : Ix q r) :
    (∑ k, wave k (-x) * freq k f) = ((q:ℂ)*r) * (f x : ℂ) := by
  unfold freq
  simp_rw [mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc,← wave_add,← sum_mul,orthogonal,neg_add_eq_zero]
  simp

theorem flat_freq (f : Ix q r → ℝ) (h : ∀ k ≠ 0, freq k f = 0) (x : Ix q r) : f x = f 0 := by
  have hc (y : Ix q r) : ((q:ℂ)*r) * (f y : ℂ) = freq 0 f := by
    rw [← inverse,sum_eq_single 0]
    · simp [wave]
    · intro k _ ne; rw [h _ ne,mul_zero]
    · simp
  have nz : (q:ℂ)*r ≠ 0 := mul_ne_zero (by exact_mod_cast NeZero.ne q) (by exact_mod_cast NeZero.ne r)
  exact Complex.ofReal_injective (mul_left_cancel₀ nz
    ((hc x).trans (hc 0).symm))

theorem freq_add (k : Ix q r) (f g : Ix q r → ℝ) :
    freq k (fun z => f z + g z) = freq k f + freq k g := by
  simp only [freq, Complex.ofReal_add,mul_add,sum_add_distrib]

theorem freq_mul (k : Ix q r) (f : Ix q r → ℝ) (a : ℝ) :
    freq k (fun z => a*f z) = a * freq k f := by
  simp only [freq, Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem freq_shift (k z : Ix q r) (f : Ix q r → ℝ) :
    freq k (fun x => f (x+z)) = wave k (-z) * freq k f := by
  unfold freq
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight z)
  intro x
  rw [← mul_assoc,← wave_add]
  simp [add_comm x z]

def pair (z : Ix q r) (f : Ix q r → ℝ) (x : Ix q r) : ℝ := f (x+z) + f (x-z)

def layers (S : Finset (ZMod q)) (t : ℕ) (f : Ix q r → ℝ) (x : Ix q r) : ℝ :=
  ∑ u ∈ S, pair (u,t) f x

theorem freq_pair (k z : Ix q r) (f : Ix q r → ℝ) :
    freq k (pair z f) = ↑(2*(wave k z).re : ℝ) * freq k f := by
  unfold pair
  simp_rw [sub_eq_add_neg]
  rw [freq_add,freq_shift,freq_shift,neg_neg,← add_mul,wave_neg,
    Complex.inv_eq_conj (wave_norm ..),add_comm,Complex.add_conj]

theorem freq_layers (k : Ix q r) (S : Finset (ZMod q)) (t : ℕ) (f : Ix q r → ℝ) :
    freq k (layers S t f) = ↑(2*∑ u ∈ S, (wave k (u,t)).re : ℝ) * freq k f := by
  trans ∑ u ∈ S, freq k (pair (u,t) f)
  · unfold freq layers
    simp only [Complex.ofReal_sum,mul_sum]
    rw [sum_comm]
  simp only [freq_pair, ← sum_mul,← Complex.ofReal_sum,← mul_sum]

end
end NutDensity
end

section
noncomputable section
open Classical Finset
namespace NutInc

open Matrix
open scoped Matrix

variable {p : ℕ} [Fact p.Prime]
def torus {A : Type} [AddCommGroup A] [DecidableEq A] (S : Finset A) : Rel A := fun i j => j-i ∈ S

namespace Shift

variable {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]

def step (p : ℕ) (x : X) : Matrix X X (ZMod p) :=
  Matrix.of fun i j => if j=i+x then 1 else 0

theorem plus (p : ℕ) (x y : X) : step p x * step p y = step p (x+y) := by
  ext i j
  rw [Matrix.mul_apply,sum_eq_single (i+x)]
  · simp [step,add_assoc]
  · intro b _ ne; simp [step,ne]
  · simp

omit [Fintype X] in
theorem base (p : ℕ) : step p (0 : X) = 1 := by
  ext i j
  simp [step,Matrix.one_apply,eq_comm]

theorem shiftPow (p : ℕ) (x : X) (m : ℕ) : step p x ^ m = step p (m • x) := by
  induction m with
  | zero => rw [pow_zero,zero_smul,base]
  | succ m h => rw [pow_succ,h,plus,succ_nsmul]

abbrev Mat (p : ℕ) (X : Type) := Matrix X X (ZMod p)

theorem frobenius (p : ℕ) [Fact p.Prime] (S : Finset X) (f : X → X) :
    (∑ x ∈ S, step p (f x))^p = ∑ x ∈ S, step p (p • f x) := by
  let : CharP (Mat p X) p := by
    constructor
    intro n
    rw [← CharP.cast_eq_zero_iff (ZMod p) p]
    constructor
    · intro e; simpa [Matrix.natCast_apply] using congrArg (fun m : Mat p X => m 0 0) e
    · intro e; ext i j; simp [Matrix.natCast_apply,e]
  induction S using Finset.induction_on with
  | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | @insert a s ha ih =>
    have c : Commute (step p (f a)) (∑ x ∈ s, step p (f x)) := by
      change _ * _ = _ * _
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro b _; rw [plus,plus,add_comm (f a) (f b)]
    rw [sum_insert ha,add_pow_char_of_commute p c,ih,shiftPow,sum_insert ha]

def table (α : Type) [Zero α] [One α] (S : Finset X) : Matrix X X α :=
  Matrix.of fun i j => if j-i ∈ S then 1 else 0

omit [Fintype X] in
theorem asSum (p : ℕ) (S : Finset X) : table (ZMod p) S = ∑ x ∈ S, step p x := by
  ext i j
  rw [Matrix.sum_apply]
  have eq (x : X) : j=i+x ↔ j-i=x := by rw [sub_eq_iff_eq_add,add_comm]
  simp [table,step,eq]

theorem powers (p : ℕ) [Fact p.Prime] (S : Finset X) (i : ℕ) :
    (table (ZMod p) S)^(p^i) = ∑ x ∈ S, step p (p^i • x) := by
  induction i with
  | zero => simp [asSum]
  | succ i ih =>
    rw [pow_succ, pow_mul,ih,frobenius p S (fun x => p^i • x)]
    simp only [← mul_smul, mul_comm p (p^i)]

theorem transfer (S : Finset X) (d : (table (ZMod p) S).det ≠ 0) :
    faithful (fun i j => j-i ∈ S) := by
  have nz : (table ℝ S).det ≠ 0 := by
    have map (α : Type) [CommRing α] :
        (Int.castRingHom α) (table ℤ S).det = (table α S).det := by
      rw [RingHom.map_det]
      congr 1; ext i j; by_cases a : j-i ∈ S <;> simp [table,a]
    intro e; apply d
    rw [← map ℝ] at e
    rw [← map (ZMod p)]
    change ((table ℤ S).det:ℝ) = 0 at e
    have t : (table ℤ S).det=0 := by exact_mod_cast e
    rw [t,map_zero]
  intro f h i
  have k : table ℝ S *ᵥ f = 0 := by
    ext j
    rw [Pi.zero_apply,← h j]
    apply sum_congr rfl
    intro l _
    by_cases m : l-j ∈ S <;> simp [table,m]
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero nz k) i

end Shift

open Shift

theorem fieldInj {A : Type} [Field A] [Fintype A] [DecidableEq A] [CharP A p]
    (S : Finset A) (nz : (S.card : ZMod p) ≠ 0) : faithful (torus S) := by
  apply transfer (p:=p) S
  have eq : (table (ZMod p) S)^p = (S.card : ZMod p) • (1 : Mat p A) := by
    have t := powers p S 1
    simp only [pow_one,nsmul_eq_mul,CharP.cast_eq_zero A p,zero_mul,base,sum_const] at t
    refine t.trans ?_
    ext i j; simp [Matrix.smul_apply,Matrix.natCast_apply,Matrix.one_apply,mul_ite]
  intro e
  have z := congrArg Matrix.det eq
  rw [Matrix.det_pow,e,zero_pow (Fact.out : p.Prime).ne_zero,
    Matrix.det_smul,Matrix.det_one,mul_one] at z
  exact pow_ne_zero _ nz z.symm

end NutInc
end
end

section
noncomputable section
open Classical Finset
namespace NutInc

variable {A : Type} [Field A] [DecidableEq A] {S : Finset A}

theorem torusRow [Fintype A] (f : A → ℝ) (i : A) :
    row (torus S) f i = ∑ a ∈ S, f (a+i) := by
  rw [row]
  trans ∑ j, if j-i ∈ S then f j else 0
  · apply sum_congr rfl
    intro j _; by_cases h : j-i ∈ S <;> simp [torus,h]
  rw [← sum_filter]
  symm
  apply sum_bij (fun a _ => a+i)
  · intro a h; simpa using h
  · intro _ _ _ _ h; exact add_right_cancel h
  · intro b m; exact ⟨b-i,(mem_filter.mp m).2,sub_add_cancel _ _⟩
  · intro _ _; rfl

def affine (i a : A) (h : a≠0) : Equiv.Perm A where
  toFun j := a*j+i
  invFun j := (j-i)/a
  left_inv j := by simp [h]
  right_inv j := by dsimp only; rw [mul_div_cancel₀ _ h,sub_add_cancel]

theorem torusAffine (z : 0 ∉ S) (cl : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) (i : A) {a : A}
    (m : a ∈ S) : preserves (torus S) (affine i a (ne_of_mem_of_not_mem m z)) := by
  have nz := ne_of_mem_of_not_mem m z
  let e : A ↪ A := ⟨(a*·),fun _ _ h => mul_left_cancel₀ nz h⟩
  have perm : S.map e = S := by
    apply eq_of_subset_of_card_le _ (by rw [card_map])
    intro y my
    obtain ⟨b,bm,rfl⟩ := mem_map.mp my
    exact cl _ m b bm
  intro x y
  change a*y+i-(a*x+i) ∈ S ↔ y-x ∈ S
  rw [add_sub_add_right_eq_sub,← mul_sub]
  change e (y-x) ∈ S ↔ y-x ∈ S
  exact (congrArg (fun T : Finset A => e (y-x) ∈ T) perm.symm).to_iff.trans (by simp)

theorem fieldGood [Fintype A] {p : ℕ} [Fact p.Prime] [CharP A p]
    (a : 0 < S.card) (b : (S.card : ZMod p) ≠ 0) (z : 0 ∉ S)
    (neg : ∀ x ∈ S, -x ∈ S) (cl : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) :
    Good (torus S) S.card := by
  refine ⟨?_,by positivity,?_,?_,fieldInj S b⟩
  · intro i j e
    change i-j ∈ S; rw [← neg_sub]; exact neg _ e
  · intro i j k l e g
    let u := affine i (j-i) (ne_of_mem_of_not_mem e z)
    let v := affine k (l-k) (ne_of_mem_of_not_mem g z)
    have hu : preserves (torus S) u := torusAffine z cl i e
    have hv : preserves (torus S) v := torusAffine z cl k g
    refine ⟨u.symm.trans v,?_,?_,?_⟩
    · intro x y; rw [Equiv.trans_apply,Equiv.trans_apply,hv _ _]
      simpa only [Equiv.apply_symm_apply] using (hu (u.symm x) (u.symm y)).symm
    · have x : u.symm i = 0 := u.symm_apply_eq.mpr (by simp [u,affine])
      rw [Equiv.trans_apply,x]; simp [v,affine]
    · have x : u.symm j = 1 := u.symm_apply_eq.mpr (by simp [u,affine])
      rw [Equiv.trans_apply,x]; simp [v,affine]
  · intro i; rw [torusRow]; simp

theorem stepGood {p : ℕ} [Fact p.Prime] {T : Finset (ZMod p)}
    (a : 0 < T.card) (b : T.card < p) (z : 0 ∉ T)
    (neg : ∀ x ∈ T, -x ∈ T) (cl : ∀ x ∈ T, ∀ y ∈ T, x*y ∈ T) :
    Good (torus T) T.card := by
  refine fieldGood (p:=p) a ?_ z neg cl
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact fun e => b.not_ge (Nat.le_of_dvd a e)

end NutInc
end
end

section
/-! The prime-coordinate graph, keeping its connection set visible. -/
noncomputable section
open NutInc Finset
namespace NutDensity

structure Frame (p x : ℕ) [NeZero p] where
  S : Finset (ZMod p)
  size : S.card = x
  nozero : 0 ∉ S
  one : 1 ∈ S
  neg : ∀ a ∈ S, -a ∈ S
  good : Good (torus S) x

theorem frame_even {p k : ℕ} [Fact p.Prime] (positive : 0 < k) (dvd : 2*k ∣ p-1) :
    Nonempty (Frame p (2*k)) := by
  obtain ⟨g,og⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card] at og
  have dv : 2*k ∣ orderOf g := og.symm ▸ dvd
  let a := g^(orderOf g/(2*k))
  have ord : orderOf a = 2*k := orderOf_pow_orderOf_div (orderOf_pos g).ne' dv
  let H := Subgroup.zpowers a
  let e : H ↪ ZMod p := ⟨fun x => x.val.val,fun _ _ m => Subtype.ext (Units.ext m)⟩
  let X := univ.map e
  have card : X.card = 2*k := by
    rw [show X = univ.map e from rfl,card_map,card_univ]
    exact Fintype.card_zpowers.trans ord
  have z : 0 ∉ X := by
    intro hz
    obtain ⟨y,_,hy⟩ := mem_map.mp hz
    exact y.val.ne_zero hy
  have o : 1 ∈ X := mem_map.mpr ⟨1,mem_univ _,rfl⟩
  have cl (x) (hx : x ∈ X) (y) (hy : y ∈ X) : x*y ∈ X := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨i*j,mem_univ _,rfl⟩
  have b : a^k ∈ H := H.pow_mem (Subgroup.mem_zpowers a) _
  have m : (a^k).val = -1 := by
    have sq : (a^k).val ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val,← pow_mul,mul_comm k 2,← ord,pow_orderOf_eq_one]
      rfl
    refine (sq_eq_one_iff.mp sq).resolve_left (fun w => ?_)
    have f : orderOf a ∣ k := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext w)
    have := Nat.le_of_dvd positive f
    omega
  have neg (x) (hx : x ∈ X) : -x ∈ X := by
    simpa only [neg_one_mul] using cl (-1) (mem_map.mpr ⟨⟨_,b⟩,mem_univ _,m⟩) x hx
  have bound := Nat.le_of_dvd (show 0 < p-1 by have := (Fact.out : p.Prime).one_lt; omega) dvd
  refine ⟨X,card,z,o,neg,?_⟩
  rw [← card]
  exact stepGood (by omega) (by omega) z neg cl

theorem frame {p x : ℕ} [Fact p.Prime] (u : 0 < x) (e : Even x) (d : x ∣ p-1) :
    Nonempty (Frame p x) := by
  obtain ⟨k,hk⟩ := e
  rw [← two_mul] at hk
  subst x
  exact frame_even (by omega) d

end NutDensity
end
end

section
/-! Power substitutions in one prime coordinate of a cyclotomic expression. -/
noncomputable section
open Polynomial Finset
namespace NutDensity.Lift

def Joint (z w x y : ℂ) := ∃ P : ℚ[X], aeval z P=x ∧ aeval w P=y

namespace Joint
variable {z w x y x' y' : ℂ} {m : ℕ}

theorem zero : Joint z w 0 0 := ⟨0,map_zero _,map_zero _⟩
theorem add (a : Joint z w x y) (b : Joint z w x' y') : Joint z w (x+x') (y+y') := by
  obtain ⟨P,rfl,rfl⟩ := a
  obtain ⟨Q,rfl,rfl⟩ := b
  exact ⟨P+Q,map_add ..,map_add ..⟩

theorem sub (a : Joint z w x y) (b : Joint z w x' y') : Joint z w (x-x') (y-y') := by
  obtain ⟨P,rfl,rfl⟩ := a
  obtain ⟨Q,rfl,rfl⟩ := b
  exact ⟨P-Q,map_sub ..,map_sub ..⟩

theorem root [NeZero m] (h : IsPrimitiveRoot z m) (g : x^m=1) (d : ℕ) :
    Joint z (z^d) x (x^d) := by
  obtain ⟨k,_,rfl⟩ := h.eq_pow_of_pow_eq_one g
  exact ⟨X^k,by simp,by simp [pow_right_comm z d k]⟩

theorem vanish [NeZero m] (h : IsPrimitiveRoot z m) {d : ℕ} (c : Nat.Coprime d m)
    (t : Joint z (z^d) x y) (e : x=0) : y=0 := by
  obtain ⟨P,rfl,rfl⟩ := t
  have b := minpoly.dvd ℚ z e
  have ir := cyclotomic.irreducible_rat (NeZero.pos m)
  rw [← h.minpoly_eq_cyclotomic_of_irreducible ir,
    (h.pow_of_coprime d c).minpoly_eq_cyclotomic_of_irreducible ir] at b
  exact aeval_eq_zero_of_dvd_aeval_eq_zero b (minpoly.aeval ℚ (z^d))
end Joint

variable {p n : ℕ} [Fact p.Prime] [NeZero n]

omit [NeZero n] in
theorem exponent (co : Nat.Coprime p n) {i j : ZMod p} (a : i≠0) (b : j≠0) :
    ∃ d k : ℕ, d=1+n*k ∧ Nat.Coprime d (p*n) ∧ (d : ZMod p)*i=j := by
  have u : (n:ZMod p)≠0 := fun e => (Fact.out : p.Prime).coprime_iff_not_dvd.mp co
    ((ZMod.natCast_eq_zero_iff ..).mp e)
  let v := (j/i-1)/n
  let d := 1+n*v.val
  have eq : (d:ZMod p)*i=j := by
    simp only [d,Nat.cast_add,Nat.cast_one,Nat.cast_mul,ZMod.natCast_zmod_val,v]
    field_simp
    ring
  have nd : ¬p∣d := fun g => b (by rw [← eq,(ZMod.natCast_eq_zero_iff ..).mpr g,zero_mul])
  exact ⟨d,v.val,rfl,((Fact.out : p.Prime).coprime_iff_not_dvd.mpr nd).symm.mul_right
    ((Nat.coprime_add_mul_left_left ..).mpr (Nat.coprime_one_left _)),eq⟩

theorem joint_term {z u : ℂ} (h : IsPrimitiveRoot z (p*n)) {d k : ℕ} (hd : d=1+n*k)
    {i j : ZMod p} (eq : (d:ZMod p)*i=j) (a : ZMod p) (hu : u^n=1) :
    Joint z (z^d) (u*phase i a) (u*phase j a) := by
  have e : u^d=u := by rw [hd,pow_add,pow_one,pow_mul,hu,one_pow,mul_one]
  have g : (phase i a)^d=phase j a := by
    rw [← eq,phase,phase,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
    congr 1
    ring
  have w := Joint.root h (x:=u*phase i a)
    (by rw [mul_pow,pow_mul (phase i a),phase_order,one_pow,mul_one,Nat.mul_comm,pow_mul,hu,one_pow]) d
  rwa [mul_pow,e,g] at w

end NutDensity.Lift
end
end

section
/-! A relation with a missing exponent in a prime coordinate specializes
to the trivial character on that coordinate. -/
noncomputable section
open Finset
namespace NutDensity.Lift
variable {p n : ℕ} [NeZero p]

/-- A sum of monomials with coefficients in the integer span of n-th roots. -/
inductive Band (n : ℕ) (S : Finset (ZMod p)) : (ZMod p → ℂ) → Prop
  | zero : Band n S (fun _ => 0)
  | atom {z : ℂ} {a : ZMod p} : z^n=1 → a∈S → Band n S (fun j => z*phase j a)
  | add {f g} : Band n S f → Band n S g → Band n S (fun j => f j+g j)
  | sub {f g} : Band n S f → Band n S g → Band n S (fun j => f j-g j)

variable {S T : Finset (ZMod p)} {f g : ZMod p → ℂ}

def plus (S T : Finset (ZMod p)) := (S ×ˢ T).image (fun z => z.1+z.2)
omit [NeZero p] in
theorem plus_card (S T : Finset (ZMod p)) : (plus S T).card ≤ S.card*T.card :=
  card_image_le.trans_eq (card_product S T)

theorem Band.widen (a : Band n S f) (h : S⊆T) : Band n T f := by
  induction a with
  | zero => exact .zero
  | atom root mem => exact .atom root (h mem)
  | add _ _ u v => exact .add u v
  | sub _ _ u v => exact .sub u v

theorem Band.mul (a : Band n S f) (b : Band n T g) :
    Band n (plus S T) (fun j => f j*g j) := by
  induction a with
  | zero => simpa only [zero_mul] using (Band.zero (p:=p) (n:=n) (S:=plus S T))
  | add _ _ u v => simp only [add_mul]; exact .add u v
  | sub _ _ u v => simp only [sub_mul]; exact .sub u v
  | @atom z x root mem =>
    induction b with
    | zero => simpa only [mul_zero] using (Band.zero (p:=p) (n:=n) (S:=plus S T))
    | add _ _ u v => simp only [mul_add]; exact .add u v
    | sub _ _ u v => simp only [mul_sub]; exact .sub u v
    | @atom y w hy hw =>
      have m : x+w ∈ plus S T := mem_image.mpr ⟨(x,w),mem_product.mpr ⟨mem,hw⟩,rfl⟩
      have e (i) : z*phase i x*(y*phase i w) = (z*y)*phase i (x+w) := by rw [phase_add]; ring
      simp only [e]
      exact .atom (by rw [mul_pow,root,hy,one_mul]) m

theorem Band.sum {X : Type} {A : Finset X} {F : X → ZMod p → ℂ}
    (h : ∀ x∈A, Band n S (F x)) : Band n S (fun j => ∑ x∈A, F x j) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert x s hx ih =>
    simp only [sum_insert hx]
    exact .add (h x (mem_insert_self ..)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem Band.smul (a : Band n S f) (x : ℕ) : Band n S (fun j => (x:ℂ)*f j) := by
  induction x with
  | zero => simp only [Nat.cast_zero,zero_mul]; exact .zero
  | succ x ih =>
    simp only [Nat.cast_succ,add_mul,one_mul]
    exact .add ih a

theorem outside {a : ZMod p} (ne : a≠0) : ∑ j, phase j a = 0 := by
  have h : phase a 1 * (∑ j, phase j a) = ∑ j, phase j a := by
    rw [mul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p))
    intro j
    simp only [Equiv.coe_addLeft,phase,one_mul,mul_add,mul_one,AddChar.map_add_eq_mul]
  exact (mul_eq_zero.mp (show (phase a 1-1)*(∑ j, phase j a) = 0 by
    rw [sub_mul,h,one_mul,sub_self])).resolve_left (fun g => ne (phase_flat (sub_eq_zero.mp g)))

theorem Band.missing (a : Band n S f) {t : ZMod p} (ht : t∉S) :
    ∑ j, phase j (-t)*f j=0 := by
  induction a with
  | zero => simp
  | add _ _ u v => simp only [mul_add,sum_add_distrib,u,v,zero_add]
  | sub _ _ u v => simp only [mul_sub,sum_sub_distrib,u,v,sub_self]
  | @atom z x _ mem =>
    have ne : -t+x ≠ 0 := fun e => ht ((neg_add_eq_zero.mp e).symm ▸ mem)
    simp only [mul_left_comm (phase _ _) z,← phase_add,← mul_sum,outside ne,mul_zero]

section Prime
variable {q : ℕ} [Fact q.Prime] [NeZero n] {A : Finset (ZMod q)} {F : ZMod q → ℂ}

theorem Band.spread (a : Band n A F) (co : Nat.Coprime q n)
    {i : ZMod q} (hi : i≠0) (e : F i=0) (j : ZMod q) (hj : j≠0) : F j=0 := by
  obtain ⟨d,k,hd,hc,eq⟩ := exponent co hi hj
  have h := Complex.isPrimitiveRoot_exp (q*n) (NeZero.ne _)
  apply Joint.vanish h hc _ e
  clear e
  induction a with
  | zero => exact .zero
  | atom u _ => exact joint_term h hd eq _ u
  | add _ _ b c => exact b.add c
  | sub _ _ b c => exact b.sub c

theorem Band.specialize (a : Band n A F) (co : Nat.Coprime q n) (few : A.card<q)
    {i : ZMod q} (e : F i=0) : F 0=0 := by
  by_cases hi : i=0
  · rwa [← hi]
  have lt : A.card<(univ : Finset (ZMod q)).card := by rwa [card_univ,ZMod.card]
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card lt
  have m := a.missing ht
  rw [sum_eq_single 0] at m
  · simpa using m
  · intro j _ ne; rw [a.spread co hi e _ ne,mul_zero]
  · simp

end Prime
end NutDensity.Lift
end
end

section
noncomputable section
open Finset
namespace NutDensity.Lift
variable {p n r : ℕ} [NeZero p] [NeZero r]

def arc (T : Finset (ZMod p)) (z : ℂ) (j : ZMod p) :=
  ∑ u ∈ T, (z*phase j u+(z*phase j u)⁻¹)
def plain (T : Finset (ZMod p)) (j : ZMod p) := ∑ u∈T, phase j u
def signed (T : Finset (ZMod p)) := T ∪ T.image Neg.neg

omit [NeZero p] in
theorem signed_card (T : Finset (ZMod p)) : (signed T).card ≤ 2*T.card := by
  refine (card_union_le ..).trans ?_
  rw [two_mul]
  exact Nat.add_le_add_left card_image_le _

theorem arc_null (T : Finset (ZMod p)) {z : ℂ} (hz : ‖z‖=1) :
    arc T z 0=(T.card:ℂ)*(2*z.re : ℝ) := by
  simp only [arc,phase_zero,mul_one,Complex.inv_eq_conj hz,Complex.add_conj,sum_const,nsmul_eq_mul]

theorem arc_band (T : Finset (ZMod p)) {z : ℂ} (hz : z^n=1) :
    Band n (signed T) (arc T z) := by
  apply Band.sum (A:=T) (F:=fun u j => z*phase j u+(z*phase j u)⁻¹)
  intro u m
  apply Band.add (.atom hz (mem_union_left _ m))
  simp only [mul_inv,← phase_neg]
  exact .atom (by rw [inv_pow,hz,inv_one]) (mem_union_right _ (mem_image.mpr ⟨u,m,rfl⟩))

theorem plain_band (T : Finset (ZMod p)) : Band n T (plain T) := by
  apply Band.sum (A:=T) (F:=fun u j => phase j u)
  intro u m
  simpa only [one_mul] using (Band.atom (n:=n) (S:=T) (one_pow n) m)

theorem plain_sum (T : Finset (ZMod p)) (no : 0∉T) : ∑ j, plain T j = 0 := by
  unfold plain
  rw [sum_comm]
  exact sum_eq_zero (fun _ m => outside (ne_of_mem_of_not_mem m no))

omit [NeZero p] in
theorem Band.const {q : ℕ} [NeZero q] {z : ℂ} (hz : z^n=1) :
    Band n ({0} : Finset (ZMod q)) (fun _ => z) := by
  simpa only [phase,zero_mul,AddChar.map_zero_eq_one,mul_one] using
    (Band.atom (S:=({0} : Finset (ZMod q))) hz (mem_singleton_self _))

theorem Band.fixed_arc {q : ℕ} [NeZero q] (T : Finset (ZMod p)) (k : ZMod r) (s : ZMod r)
    (j : ZMod p) :
    Band (r*p) ({0} : Finset (ZMod q)) (fun _ => arc T (phase k s) j) := by
  apply Band.sum (A:=T) (F:=fun u _ => phase k s*phase j u+(phase k s*phase j u)⁻¹)
  intro u _
  have h : (phase k s*phase j u)^(r*p)=1 := by
    rw [mul_pow,pow_mul,phase_order,one_pow,one_mul,Nat.mul_comm,pow_mul,phase_order,one_pow]
  exact .add (.const h) (.const (by rw [inv_pow,h,inv_one]))

section Prime
variable {w : ℕ} [Fact w.Prime]

theorem plain_ne {T : Finset (ZMod w)} (pos : 0<T.card) (no : 0∉T)
    (i : ZMod w) : plain T i ≠ 0 := by
  have lt : T.card<w := by
    exact lt_of_lt_of_eq (card_lt_card ⟨subset_univ _,fun e => no (e (mem_univ _))⟩)
      (card_univ.trans (ZMod.card w))
  intro h
  have e := (plain_band T).specialize (Nat.coprime_one_right _) lt h
  simp [plain,pos.ne'] at e

theorem arc_ne {T : Finset (ZMod w)} (pos : 0<T.card) (lt : 2*T.card<w)
    (co : Nat.Coprime w r) (o : Odd r) (k s : ZMod r) (j : ZMod w) :
    arc T (phase k s) j ≠ 0 := by
  intro h
  have e := (arc_band T (phase_order k s)).specialize co ((signed_card T).trans_lt lt) h
  rw [arc_null _ (norm_unit (NeZero.ne _) (phase_order ..))] at e
  exact (mul_ne_zero (by exact_mod_cast pos.ne')
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (phase_real_ne o k s)))) e

end Prime
end NutDensity.Lift
end
end

section
noncomputable section
open Finset
namespace NutDensity.Lift
variable {w : ℕ} [Fact w.Prime] {U V : Finset (ZMod w)}

theorem see_one (one : (1:ZMod w)∈U) :
    0 < (∑ j, phase j (-1)*arc U 1 j).re := by
  have all (a : ZMod w) : ∑ j, phase j (-1)*phase j a =
      if a=1 then (w:ℂ) else 0 := by
    simp only [← phase_add]
    split
    · subst a; simp [phase,ZMod.card]
    · exact outside (fun e => ‹a≠1› (neg_add_eq_zero.mp e).symm)
  simp only [arc,mul_sum,one_mul,← phase_neg,mul_add]
  rw [sum_comm]
  simp only [sum_add_distrib,all,Complex.add_re,Complex.re_sum]
  refine add_pos_of_pos_of_nonneg ?_ ?_
  · apply sum_pos' (fun i _ => by split <;> simp)
    exact ⟨1,one,by simpa using (Fact.out : w.Prime).pos⟩
  exact sum_nonneg (fun _ _ => by split <;> simp)

theorem separate (one : 1∈U) (avoid : (1:ZMod w)∉signed V) (same : U.card=V.card)
    (lt : 4*U.card<w) {j : ZMod w} (e : arc U 1 j ^2=arc V 1 j ^2) : j=0 := by
  by_contra ne
  let S := signed U ∪ signed V
  have p : Band 1 S (arc U 1) :=
    (arc_band U (one_pow 1)).widen subset_union_left
  have q : Band 1 S (arc V 1) :=
    (arc_band V (one_pow 1)).widen subset_union_right
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with t|t
  · have eq (k) : arc U 1 k = arc V 1 k := by
      by_cases h : k=0
      · rw [h,arc_null _ norm_one,arc_null _ norm_one,same]
      exact sub_eq_zero.mp ((p.sub q).spread (Nat.coprime_one_right _) ne (sub_eq_zero.mpr t) k h)
    have a := see_one one
    simp only [eq,(arc_band V (one_pow 1)).missing avoid,Complex.zero_re,lt_self_iff_false] at a
  · have bound : S.card<w := by
      have a := signed_card U
      have b := signed_card V
      have c : S.card ≤ (signed U).card+(signed V).card := card_union_le _ _
      omega
    have h : arc U 1 0+arc V 1 0=0 :=
      (p.add q).specialize (Nat.coprime_one_right _) bound (i:=j) (by simp [t])
    have u : 0<U.card := card_pos.mpr ⟨1,one⟩
    rw [arc_null _ norm_one,arc_null _ norm_one,← same,←two_mul] at h
    exact (mul_ne_zero two_ne_zero
      (mul_ne_zero (by exact_mod_cast u.ne') (by norm_num))) h

end NutDensity.Lift
end
end

section
noncomputable section
open Finset
namespace NutDensity.Lift
variable {q n : ℕ} [Fact q.Prime] [NeZero n]

/-- A partial sum over a proper nonempty set of nonzero residues cannot
coincide with a fixed nonzero quotient of sums of n-th roots. -/
theorem no_match {S : Finset (ZMod q)} (no : 0∉S) (few : S.card+1<q)
    (co : Nat.Coprime q n) {a b : ℂ}
    (A : Band n ({0} : Finset (ZMod q)) (fun _ => a))
    (B : Band n ({0} : Finset (ZMod q)) (fun _ => b))
    (nz : b≠0) {i : ZMod q} (eq : plain S i*a=b) : i=0 := by
  by_contra hi
  let R := plus S {0} ∪ ({0} : Finset (ZMod q))
  have h : Band n R (fun j => plain S j * a - b) :=
    .sub (((plain_band S).mul A).widen subset_union_left) (B.widen subset_union_right)
  have lt : R.card<q := by
    apply (card_union_le ..).trans_lt
    have e := plus_card S {0}
    rw [card_singleton,mul_one] at e
    rw [card_singleton]; omega
  have atall (j) : plain S j*a=b := by
    apply sub_eq_zero.mp
    by_cases e : j=0
    · subst j; exact h.specialize co lt (i:=i) (sub_eq_zero.mpr eq)
    exact h.spread co hi (sub_eq_zero.mpr eq) j e
  have sum := Finset.sum_congr (s₁:=univ) rfl (fun j _ => atall j)
  rw [← sum_mul,plain_sum S no,zero_mul,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at sum
  exact (mul_ne_zero (by exact_mod_cast (Fact.out : q.Prime).ne_zero) nz) sum.symm

variable {r w : ℕ} [NeZero r] [Fact w.Prime]

theorem base_flat {S : Finset (ZMod q)} (no : 0∉S) (few : S.card+1<q) (pos : 0<S.card)
    {V : Finset (ZMod w)} (v : 0<V.card) (small : 2*V.card<w)
    (co : Nat.Coprime q (r*w)) (cp : Nat.Coprime w r) (o : Odd r)
    (U : Finset (ZMod w)) (t b k : ZMod r) (j : ZMod w) (i : ZMod q)
    (h : plain S i * arc U (phase k t) j * arc U (phase k 1) j =
      (S.card:ℂ) * (arc V (phase k b) j)^2) : i=0 := by
  have same : plus ({0} : Finset (ZMod q)) {0} = {0} := by simp [plus]
  have a := (Band.fixed_arc (q:=q) U k t j).mul (Band.fixed_arc U k 1 j)
  have z := Band.fixed_arc (q:=q) V k b j
  have c := (z.mul z).smul S.card
  rw [same] at a c
  rw [mul_assoc,sq] at h
  exact no_match no few co a c (mul_ne_zero (by exact_mod_cast pos.ne')
    (mul_ne_zero (arc_ne v small cp o k b j) (arc_ne v small cp o k b j))) h

end NutDensity.Lift
end
end

section
noncomputable section
open Finset
namespace NutDensity.Lift
variable {r t b : ℕ} [NeZero r] {w q : ℕ} [Fact w.Prime] [Fact q.Prime]

private theorem divides {k : ZMod r} {p : ℕ} (hp : p ∣ orderOf (phase k 1))
    (ht : 0 < t) (h : phase k t = phase k 1 ∨ phase k t = (phase k 1)⁻¹) :
    echo p t := by
  rw [phase_power] at h
  rcases h with h|h
  · left
    apply dvd_trans hp
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply mul_right_cancel₀ (phase_ne k 1)
    rwa [← pow_succ,Nat.sub_add_cancel ht,one_mul]
  right
  exact dvd_trans hp (orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_succ,h,inv_mul_cancel₀ (phase_ne k 1)]))

theorem residual (o : Odd r) (ht : 0<t) (hb : 0<b) (hs : safe r t b) (k : ZMod r)
    (h : (phase k t).re * (phase k 1).re = (phase k b).re^2) : k=0 := by
  have m : resonance ({0} : Finset ℕ) (fun _ => phase k t) (phase k 1) (phase k b) := by
    simpa [resonance] using h
  obtain ⟨u,v⟩ := phase_rigidity o (fun _ _ => phase_order ..) (phase_order ..) (phase_order ..)
    (fun e => by rw [phase_flat e,phase_zero]) (singleton_nonempty _) m
  by_contra ne
  have no : orderOf (phase k 1) ≠ 1 := fun e => ne (phase_flat (orderOf_eq_one_iff.mp e))
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd no
  exact hs p hp (d.trans (orderOf_dvd_iff_pow_eq_one.mpr (phase_order ..)))
    (divides d ht (u 0 (mem_singleton_self _))) (divides d hb v)

theorem nonresonance {U V : Finset (ZMod w)} (one : 1∈U) (same : U.card=V.card)
    (avoid : 1∉signed V) (few : 8*U.card^2<w) (co : Nat.Coprime w r) (o : Odd r)
    (ht : 0<t) (hb : 0<b) (hs : safe r t b) (k : ZMod r) (j : ZMod w)
    (h : arc U (phase k t) j * arc U (phase k 1) j = (arc V (phase k b) j)^2) :
    k=0 ∧ j=0 := by
  have pos : 0<U.card := card_pos.mpr ⟨1,one⟩
  have a := arc_band U (phase_order k t)
  have d := arc_band U (phase_order k 1)
  have e := arc_band V (phase_order k b)
  have band := ((a.mul d).widen (subset_union_left (s₂:=plus (signed V) (signed V)))).sub
    ((e.mul e).widen subset_union_right)
  have lt : (plus (signed U) (signed U) ∪ plus (signed V) (signed V)).card < w := by
    apply (card_union_le ..).trans_lt
    have bnd (T : Finset (ZMod w)) : (plus (signed T) (signed T)).card ≤ 2*T.card*(2*T.card) :=
      (plus_card ..).trans (Nat.mul_le_mul (signed_card T) (signed_card T))
    have u := bnd U
    have v := bnd V
    rw [← same] at v
    nlinarith
  rw [sq] at h
  have g := sub_eq_zero.mp (band.specialize co lt (i:=j) (sub_eq_zero.mpr h))
  rw [arc_null _ (norm_unit (NeZero.ne _) (phase_order ..)),
      arc_null _ (norm_unit (NeZero.ne _) (phase_order ..)),
      arc_null _ (norm_unit (NeZero.ne _) (phase_order ..)), ← same] at g
  have g' : (phase k t).re * (phase k 1).re = (phase k b).re^2 := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ (show (4:ℂ)*(U.card:ℂ)^2 ≠ 0 from
      mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast pos.ne')))
    push_cast at g ⊢
    linear_combination g
  have z := residual o ht hb hs k g'
  subst k
  simp only [phase_zero] at h
  exact ⟨rfl,separate one avoid same (by nlinarith) (by rw [sq,sq]; exact h)⟩

end NutDensity.Lift
end
end
