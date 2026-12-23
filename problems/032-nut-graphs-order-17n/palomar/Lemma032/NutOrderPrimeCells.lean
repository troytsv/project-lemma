module

public import Lemma032.NutOrderBoards
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

section
noncomputable section
open Finset Classical
namespace NutBlocks

variable {p : ℕ} [Fact p.Prime]

theorem walk (P : ZMod p → Prop) (step : ∀ i, P (i+1) ↔ P i) (i : ZMod p) :
    P i ↔ P 0 := by
  have w (k : ℕ) : P k ↔ P 0 := by
    induction k with
    | zero => simp
    | succ k h => rw [Nat.cast_succ,step,h]
  simpa using w i.val

namespace Board
variable {I A B : Type} {D : Board I A B} {u : FibrePerm I A} {v : FibrePerm I B}

structure Numbering (D : Board I A B) (p : ℕ) where
  left : A → ZMod p ≃ I
  right : B → ZMod p ≃ I
  f : FibrePerm I A
  g : FibrePerm I B
  motion : D.Motion f g
  fixL : f.2 = 1
  fixR : g.2 = 1
  nextL : ∀ a i, f.1 (left a i,a) = (left a (i+1),a)
  nextR : ∀ b i, g.1 (right b i,b) = (right b (i+1),b)

def Numbering.rev (N : D.Numbering p) : D.rev.Numbering p :=
  ⟨N.right,N.left,N.g,N.f,N.motion.rev,N.fixR,N.fixL,N.nextR,N.nextL⟩

theorem blocks.iterates (h : blocks u) (a : A) (fix : u.2 = 1) (i : I) (n : ℕ) :
    u.1^[n] (i,a) = ((h.localPerm a)^[n] i,a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,h.pair,fix,Function.iterate_succ_apply']; rfl

omit [Fact p.Prime] in
theorem blocks.local_order (h : blocks u) (a : A) (fix : u.2 = 1)
    (hp : u.1 ^ p = 1) : (h.localPerm a)^p = 1 := by
  ext i
  have hh := h.iterates a fix i p
  rw [← Equiv.Perm.coe_pow,hp,← Equiv.Perm.coe_pow] at hh
  exact congrArg Prod.fst hh.symm

variable [Fintype I]

theorem blocks.number (h : blocks u) (fix : u.2 = 1) (hp : u.1 ^ p = 1)
    (hi : Fintype.card I = p) {x : I × A} (moves : u.1 x ≠ x) :
    ∃ e : ZMod p ≃ I, ∀ i, u.1 (e i,x.2) = (e (i+1),x.2) := by
  rcases x with ⟨i,a⟩
  have ne : h.localPerm a i ≠ i := by
    intro e
    apply moves
    rw [h.pair,fix,e]; rfl
  obtain ⟨e,next⟩ := coordinates hi (h.local_order a fix hp) i ne
  refine ⟨e,fun j => ?_⟩
  rw [h.pair,fix,next]; rfl

theorem Motion.other_moves (m : D.Motion u v) (fix : u.2 = 1) (hp : u.1 ^ p = 1)
    (hi : Fintype.card I = p) {c : ℕ} (pos : 0 < c) (small : c < p)
    (reg : D.rev.Uniform c) (moved : ∃ x, u.1 x ≠ x) (y : I × B) : v.1 y ≠ y := by
  rintro hy
  obtain ⟨x,hx⟩ := moved
  obtain ⟨e,next⟩ := m.first.number fix hp hi hx
  let P (i : I) := D.C (i,x.2) y
  have step (i : ZMod p) : P (e (i+1)) ↔ P (e i) := by
    simpa only [P,next,hy] using m.mixed (e i,x.2) y
  have eq (j : I) : P j ↔ P (e 0) := by
    obtain ⟨i,rfl⟩ := e.surjective j
    exact walk (fun k => P (e k)) step i
  have card : count P = c := reg y x.2
  by_cases h : P (e 0)
  · have all (j : I) := (eq j).mpr h
    simp [count,all,hi] at card; omega
  · have no (j : I) := mt (eq j).mp h
    simp [count,no] at card; omega

theorem numbering [Fintype A] [Fintype B] [Nonempty I] [Nonempty A] [Nonempty B]
    (d : D.Pattern) (hi : Fintype.card I = p) (ma : Fintype.card A < p)
    (mb : Fintype.card B < p) {c : ℕ} (pos : 0 < c) (small : c < p)
    (l : D.Uniform c) (r : D.rev.Uniform c) : Nonempty (D.Numbering p) := by
  obtain ⟨f,g,m,fa,gb,hf,hg,h⟩ := prime_element d hi ma mb
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  have l0 : ∃ x, f.1 x ≠ x := h.elim id
    (fun t => ⟨(i,a),m.rev.other_moves gb hg hi pos small l t _⟩)
  have right := m.other_moves fa hf hi pos small r l0
  have left := m.rev.other_moves gb hg hi pos small l ⟨(i,b),right _⟩
  choose e he using fun z => m.first.number fa hf hi (left (i,z))
  choose o ho using fun z => m.second.number gb hg hi (right (i,z))
  exact ⟨⟨e,o,f,g,m,fa,gb,he,ho⟩⟩

end Board
end NutBlocks
end
end

section
/-! Polynomial proof of the prime circulant lemma, following the idea
of averaging translates in Peter Müller's proof of Burnside's theorem. -/
noncomputable section
open Finset Polynomial
namespace NutBlocks

variable {p : ℕ} [Fact p.Prime]

def harmonic (U : Finset (ZMod p)) (f : (ZMod p)[X]) : Prop :=
  ∀ x, ∑ u ∈ U, (f.eval (x+u)-f.eval x) = 0

namespace harmonic

variable {U : Finset (ZMod p)} {f g : (ZMod p)[X]}

theorem sub (hf : harmonic U f) (hg : harmonic U g) : harmonic U (f-g) := by
  intro x
  have e := congrArg₂ (· - ·) (hf x) (hg x)
  rw [sub_zero,← sum_sub_distrib] at e
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro u _
  simp only [eval_sub]
  ring

theorem scale (h : harmonic U f) (a : ZMod p) : harmonic U (C a * f) := by
  intro x
  simp only [eval_mul,eval_C,← mul_sub,← mul_sum,h x,mul_zero]

theorem constant (hg : g.natDegree = 0) : harmonic U g := by
  rw [eq_C_of_natDegree_eq_zero hg]
  intro x
  simp

theorem diff (hf : harmonic U f) (small : f.natDegree < p) :
    harmonic U (derivative f) := by
  let H := ∑ u ∈ U, (taylor u f - f)
  have bound : H.natDegree ≤ f.natDegree := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_sub_le _ _).trans (by rw [natDegree_taylor,max_self])
  have H0 : H = 0 := by
    by_contra hn
    obtain ⟨x,hx⟩ := H.exists_eval_ne_zero_of_natDegree_lt_card hn (by
      rw [Cardinal.mk_fintype,ZMod.card]
      exact_mod_cast bound.trans_lt small)
    apply hx
    simp only [H,eval_finsetSum,eval_sub,taylor_eval,hf x]
  have e := congrArg derivative H0
  simp only [H,map_sum,map_sub,← taylor_derivative,map_zero] at e
  intro x
  simpa only [eval_finsetSum,eval_sub,taylor_eval,eval_zero] using congrArg (eval x) e

theorem diff_degree (hd : f.natDegree ≠ 0) (small : f.natDegree < p) :
    f.derivative.natDegree = f.natDegree - 1 := by
  refine (natDegree_derivative_le f).antisymm (le_natDegree_of_ne_zero ?_)
  rw [coeff_derivative,← Nat.cast_add_one,Nat.sub_add_cancel (by omega : 1 ≤ f.natDegree)]
  apply mul_ne_zero
  · exact leadingCoeff_ne_zero.mpr (by rintro rfl; exact hd natDegree_zero)
  · rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) small

/-- For polynomials of degree below the characteristic the space is an initial
segment of the degree filtration. -/
theorem lower {f g : (ZMod p)[X]} (hf : harmonic U f) (small : f.natDegree < p)
    (h : g.natDegree ≤ f.natDegree) : harmonic U g := by
  by_cases hg : g.natDegree = 0
  · exact constant hg
  have pos : f.natDegree ≠ 0 := by omega
  have hd := diff_degree pos small
  have lt : f.derivative.natDegree < f.natDegree := by omega
  have ih (t : (ZMod p)[X]) (l : t.natDegree < f.natDegree) : harmonic U t :=
    (hf.diff small).lower (lt.trans small) (by omega)
  rcases h.eq_or_lt with h|h
  · have nz : g ≠ 0 := by rintro rfl; exact hg natDegree_zero
    have n : f ≠ 0 := by rintro rfl; exact pos natDegree_zero
    let c := g.leadingCoeff / f.leadingCoeff
    have hc : c ≠ 0 :=
      div_ne_zero (leadingCoeff_ne_zero.mpr nz) (leadingCoeff_ne_zero.mpr n)
    have dec : (g - C c * f).degree < g.degree := by
      apply degree_sub_lt_left _ nz
      · rw [leadingCoeff_mul,leadingCoeff_C]; exact (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr n)).symm
      · rw [degree_eq_natDegree nz,degree_eq_natDegree
          (mul_ne_zero (C_ne_zero.mpr hc) n),natDegree_C_mul hc,h]
    have l : (g - C c * f).natDegree < f.natDegree := by
      by_cases z : g - C c * f = 0
      · rw [z,natDegree_zero]; omega
      rw [natDegree_lt_iff_degree_lt z,← h,← degree_eq_natDegree nz]
      exact dec
    have t := (ih _ l).sub (hf.scale (-c))
    simpa only [map_neg,neg_mul,sub_neg_eq_add,sub_add_cancel] using t
  · exact ih g h
termination_by f.natDegree

end harmonic
end NutBlocks
end
end

section
noncomputable section
open Finset Polynomial
namespace NutBlocks

variable {p : ℕ} [Fact p.Prime]

def linearMove (f : Equiv.Perm (ZMod p)) : Prop :=
  ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x, f x = a*x+b

namespace PrimeMotion

theorem interpolate (σ : Equiv.Perm (ZMod p)) :
    ∃ f : (ZMod p)[X], f.natDegree < p ∧ ∀ x, f.eval x = σ x := by
  have pp : p.Prime := Fact.out
  have l := pp.two_le
  let f := fun i : ZMod p => C (σ i) * (1 - (X - C i)^(p-1))
  refine ⟨∑ i, f i,?_,?_⟩
  · apply lt_of_le_of_lt _ (show p-1 < p by omega)
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_mul_le).trans
    rw [natDegree_C,zero_add]
    apply (natDegree_sub_le _ _).trans
    simp
  intro x
  rw [eval_finsetSum,sum_eq_single x]
  · simp [f,zero_pow (show p-1 ≠ 0 by omega)]
  · intro i _ ne
    simp [f,ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr (Ne.symm ne))]
  · simp

variable {U : Finset (ZMod p)} {σ : Equiv.Perm (ZMod p)}

structure Proper (U : Finset (ZMod p)) : Prop where
  pos : 0 < U.card
  zero : 0 ∉ U
  bound : 2*U.card < p

def acts (U : Finset (ZMod p)) (σ : Equiv.Perm (ZMod p)) : Prop :=
  ∀ x y, σ y - σ x ∈ U ↔ y-x ∈ U

theorem change (a : acts U σ) (g : ZMod p → ZMod p) (x : ZMod p) :
    ∑ u ∈ U, (g (σ (x+u))-g (σ x)) = ∑ v ∈ U, (g (σ x+v)-g (σ x)) := by
  apply sum_bij (fun u _ => σ (x+u)-σ x)
  · intro u h; simpa [a x (x+u)] using h
  · intro i _ j _ h
    exact add_left_cancel (σ.injective (sub_left_inj.mp h))
  · intro v hv
    refine ⟨σ.symm (σ x + v)-x,?_,?_⟩
    · rw [← a x]; simpa
    · simp
  · intro i _; simp

theorem cutoff (pr : Proper U) {f : (ZMod p)[X]} (h : harmonic U f)
    (lt : f.natDegree < p) : f.natDegree < U.card := by
  by_contra! he
  have hq : harmonic U (∏ i ∈ U, (X - C i)) :=
    h.lower lt ((natDegree_finsetProd_X_sub_C_eq_card U id).le.trans he)
  have e := hq 0
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at e
  rw [sum_eq_zero (fun u hu => by
    rw [eval_prod]; exact prod_eq_zero hu (by simp))] at e
  have zero := sub_eq_zero.mp e
  have nz : (U.card : ZMod p) ≠ 0 :=
    fun b => (Nat.not_dvd_of_pos_of_lt pr.pos (by have := pr.bound; omega : U.card < p))
      ((ZMod.natCast_eq_zero_iff _ _).mp b)
  apply mul_ne_zero nz _ zero.symm
  rw [eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i hi
  simp [ne_of_mem_of_not_mem hi pr.zero]

theorem climb (pr : Proper U) (a : acts U σ) (f : (ZMod p)[X])
    (e : ∀ x, f.eval x = σ x) (d : 2 ≤ f.natDegree)
    (j : ℕ) (pos : 0 < j) (h : harmonic U (f^j)) (lt : j*f.natDegree < p) : False := by
  have k : j*f.natDegree < U.card := by
    rw [← natDegree_pow]
    exact cutoff pr h (by rwa [natDegree_pow])
  have le : 2*j ≤ j*f.natDegree := by rw [mul_comm]; exact Nat.mul_le_mul_left _ d
  have s : harmonic U (X^(2*j)) := by
    apply h.lower (by rwa [natDegree_pow])
    simpa [natDegree_pow] using le
  have b : harmonic U (f^(2*j)) := by
    intro x
    simp only [eval_pow,e]
    rw [change a (fun y => y^(2*j)) x]
    simpa only [eval_pow,eval_X] using s (σ x)
  have m := pr.bound
  exact climb pr a f e d (2*j) (by omega) b (by rw [Nat.mul_assoc]; omega)
termination_by p-j*f.natDegree
decreasing_by rw [Nat.mul_assoc]; omega

theorem small (pr : Proper U) (a : acts U σ) : linearMove σ := by
  obtain ⟨f,l,e⟩ := interpolate σ
  have h : harmonic U (f-X) := by
    intro x
    have idsum := change a id x
    simp only [id_eq,add_sub_cancel_left] at idsum
    refine Eq.trans ?_ (sub_eq_zero.mpr idsum)
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [eval_sub,eval_X,e]
    ring
  have degree : f.natDegree < 2 := by
    by_contra! d
    have b : (f-X).natDegree = f.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega)
    have hx : harmonic U X := h.lower (by rwa [b]) (by rw [natDegree_X,b]; omega)
    have hf : harmonic U f := by
      simpa only [neg_one_mul,map_neg,map_one,sub_neg_eq_add,sub_add_cancel] using
        h.sub (hx.scale (-1))
    exact climb pr a f e d 1 (by decide) (by rwa [pow_one]) (by simpa)
  have z (x : ZMod p) : σ x = f.coeff 1*x+f.coeff 0 := by
    rw [← e,f.as_sum_range_C_mul_X_pow' degree,eval_finsetSum]
    simp [sum_range_succ,add_comm]
  refine ⟨_,_,?_,z⟩
  intro h0
  exact zero_ne_one (σ.injective (show σ 0 = σ 1 by rw [z 0,z 1,h0]; simp))

end PrimeMotion
end NutBlocks
end
end

section
noncomputable section
open Finset
namespace NutBlocks
namespace PrimeMotion

variable {p : ℕ} [Fact p.Prime]

/-- A non-affine symmetry forces a single off-diagonal value. -/
theorem oneColour {E : Type} (w : ZMod p → E)
    {σ : Equiv.Perm (ZMod p)} (bad : ¬linearMove σ)
    (fix : ∀ x y, w (σ y - σ x) = w (y-x)) {i j : ZMod p}
    (hi : i ≠ 0) (hj : j ≠ 0) : w i = w j := by
  classical
  let S (c : E) := univ.filter (fun k => k ≠ 0 ∧ w k = c)
  have big (z : ZMod p) (h : z ≠ 0) : p ≤ 2*(S (w z)).card := by
    by_contra! he
    apply bad
    apply small (U:=S (w z))
    · exact ⟨card_pos.mpr ⟨z,by simp [S,h]⟩,by simp [S],he⟩
    · intro x y
      simp [S,fix x y,sub_ne_zero,σ.injective.eq_iff]
  by_contra ne
  have dis : Disjoint (S (w i)) (S (w j)) := by
    rw [disjoint_left]
    intro x a b
    exact ne ((mem_filter.mp a).2.2.symm.trans (mem_filter.mp b).2.2)
  have sub : S (w i) ∪ S (w j) ⊆ (univ.erase (0 : ZMod p)) := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_union.mp hx).elim (fun h => (mem_filter.mp h).2.1)
      (fun h => (mem_filter.mp h).2.1),mem_univ _⟩
  have e := card_le_card sub
  rw [card_union_of_disjoint dis,card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at e
  have bi := big i hi
  have bj := big j hj
  have := (Fact.out : p.Prime).pos
  omega

def permutes (S : Finset (ZMod p)) (a b : ZMod p) : Prop :=
  ∀ x, a*x+b ∈ S ↔ x ∈ S

theorem fixes_mean {S : Finset (ZMod p)} {a b : ZMod p}
    (unit : a ≠ 0) (pres : permutes S a b) :
    a*(∑ x ∈ S, x) + (S.card : ZMod p)*b = ∑ x ∈ S, x := by
  rw [mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_bij (fun x _ => a*x+b)
  · exact fun i h => (pres _).mpr h
  · intro i _ j _ h
    exact mul_left_cancel₀ unit (add_right_cancel h)
  · intro y hy
    have f : a*((y-b)/a)+b = y := by rw [mul_div_cancel₀ _ unit,sub_add_cancel]
    exact ⟨(y-b)/a,(pres _).mp (by rwa [f]),f⟩
  · intro _ _; rfl

variable (S : Finset (ZMod p))

def slopes : Subgroup (ZMod p)ˣ where
  carrier := {a | ∃ b, permutes S a.val b}
  one_mem' := ⟨0,by intro i; simp⟩
  mul_mem' := by
    rintro a b ⟨i,f⟩ ⟨j,g⟩
    exact ⟨a.val*j+i,fun x => by rw [Units.val_mul,mul_assoc,← add_assoc,
      ← mul_add,f (b.val*x+j),g x]⟩
  inv_mem' := by
    rintro a ⟨b,h⟩
    refine ⟨-a⁻¹.val*b,fun x => ?_⟩
    rw [← h (a⁻¹.val*x+-a⁻¹.val*b),mul_add,← mul_assoc,← mul_assoc,mul_neg,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul,neg_one_mul,
      add_assoc,neg_add_cancel,add_zero]

theorem divides (pos : 0 < S.card) (lt : S.card < p)
    (move : ∀ x ∈ S, ∀ y ∈ S, ∃ a b, a ≠ 0 ∧ permutes S a b ∧ a*x+b = y) :
    S.card ∣ p-1 := by
  classical
  by_cases one : S.card = 1
  · rw [one]; exact one_dvd _
  have nz : (S.card : ZMod p) ≠ 0 :=
    fun e => (Nat.not_dvd_of_pos_of_lt pos lt) ((ZMod.natCast_eq_zero_iff _ _).mp e)
  let μ := (∑ x ∈ S, x) / (S.card : ZMod p)
  have mean {a b : ZMod p} (r : a ≠ 0) (s : permutes S a b) :
      a*μ+b = μ := by
    apply mul_left_cancel₀ nz
    rw [mul_add,mul_left_comm]
    have he : (S.card : ZMod p)*μ = ∑ x ∈ S, x := mul_div_cancel₀ _ nz
    rw [he]
    exact fixes_mean r s
  obtain ⟨x,hx,ne⟩ : ∃ x ∈ S, x ≠ μ := by
    by_contra! h
    have := card_le_card (show S ⊆ {μ} from fun z hz => mem_singleton.mpr (h z hz))
    rw [card_singleton] at this
    omega
  have go (a : slopes S) : a.val.val*(x-μ)+μ ∈ S := by
    obtain ⟨b,hb⟩ := a.property
    have e := mean a.val.ne_zero hb
    rw [mul_sub,sub_add_eq_add_sub,add_sub_assoc,← eq_sub_of_add_eq'
      (show a.val.val * μ + b = μ from e)]
    exact (hb _).mpr hx
  let f : slopes S → S := fun a => ⟨_,go a⟩
  have eq : Fintype.card (slopes S) = S.card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr (Equiv.ofBijective f _)
    constructor
    · intro a b h
      exact Subtype.ext (Units.ext (mul_right_cancel₀ (sub_ne_zero.mpr ne)
        (add_right_cancel (congrArg Subtype.val h))))
    · rintro ⟨y,hy⟩
      obtain ⟨a,b,r,s,act⟩ := move x hx y hy
      refine ⟨⟨Units.mk0 a r,b,s⟩,Subtype.ext ?_⟩
      change a*(x-μ)+μ = y
      rw [mul_sub,sub_add_eq_add_sub,add_sub_assoc,← eq_sub_of_add_eq' (mean r s),act]
  have d := (slopes S).card_subgroup_dvd_card
  rwa [Nat.card_eq_fintype_card,eq,Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card] at d

end PrimeMotion
end NutBlocks
end
end

section
/-! A common opposite cell controls the two ends of an internal edge.
All matrices in this argument have integer entries. -/
noncomputable section
open Finset Matrix
open scoped Matrix
namespace NutBlocks
namespace Cells

variable {p : ℕ} [Fact p.Prime]
abbrev Mat (p : ℕ) := Matrix (ZMod p) (ZMod p) ℤ

def bit (S : Finset (ZMod p)) : Mat p :=
  Matrix.of fun i j => if j-i ∈ S then 1 else 0

def tied (M : Mat p) (σ τ : Equiv.Perm (ZMod p)) := ∀ i j, M (σ i) (τ j) = M i j

def move (k : ZMod p) : Equiv.Perm (ZMod p) := Equiv.addRight k

def cyclic (M : Mat p) : Prop := ∀ k, tied M (move k) (move k)

variable {M N : Mat p} {σ τ ρ : Equiv.Perm (ZMod p)}

theorem tied.mul (a : tied M σ τ) (b : tied N τ ρ) : tied (M*N) σ ρ := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp τ]
  exact sum_congr rfl (fun k _ => by rw [a i k,b k j])

omit [Fact p.Prime] in
theorem tied.tr (a : tied M σ τ) : tied Mᵀ τ σ := fun i j => a j i

theorem cyclic.mul (a : cyclic M) (b : cyclic N) : cyclic (M*N) :=
  fun k => (a k).mul (b k)

theorem cyclic.tr (a : cyclic M) : cyclic Mᵀ := fun k => (a k).tr

theorem cyclic.bit (S : Finset (ZMod p)) : cyclic (Cells.bit S) := by
  intro k i j
  simp [Cells.bit,move]

theorem cyclic.entry (h : cyclic M) (i j : ZMod p) : M i j = M 0 (j-i) := by
  simpa [move,sub_eq_add_neg] using (h (-i) i j).symm

theorem cyclic.commute (a : cyclic M) (b : cyclic N) : M*N = N*M := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  let f : Equiv.Perm (ZMod p) := ⟨fun k => i+j-k,fun k => i+j-k,
    fun k => by simp,fun k => by simp⟩
  rw [← Equiv.sum_comp f]
  apply sum_congr rfl
  intro k _
  change M i (i+j-k) * N (i+j-k) j = _
  rw [mul_comm,a.entry i _,b.entry _ j,b.entry i k,a.entry k j]
  congr 2 <;> ring

theorem bit_sum (S : Finset (ZMod p)) (i : ZMod p) : ∑ j, bit S i j = S.card := by
  rw [← Equiv.sum_comp (move i)]
  simp [bit,move]

theorem bit_col (S : Finset (ZMod p)) (j : ZMod p) : ∑ i, bit S i j = S.card := by
  let f : Equiv.Perm (ZMod p) := ⟨fun i => j-i,fun i => j-i,fun i => by simp,fun i => by simp⟩
  rw [← Equiv.sum_comp f]
  simp [bit,f]

/-- p times the first entry minus the column sum. The test kills constant columns. -/
def test (M : Mat p) : ℤ := (p : ℤ)*M 0 0 - ∑ i, M i 0

theorem test_one : test (1 : Mat p) = (p : ℤ)-1 := by
  simp [test,Matrix.one_apply]

theorem test_gram (S : Finset (ZMod p)) :
    test (bit S * (bit S)ᵀ) = (S.card : ℤ)*(p-S.card) := by
  have diag : (bit S * (bit S)ᵀ) 0 0 = (S.card : ℤ) := by
    rw [Matrix.mul_apply,← bit_sum S 0]
    exact sum_congr rfl (fun i _ => by simp [bit])
  unfold test
  rw [diag]
  simp only [Matrix.mul_apply,transpose_apply]
  rw [sum_comm]
  simp_rw [← sum_mul,bit_col,← mul_sum,bit_sum]
  ring

def scalar (M : Mat p) (k : ℤ) : Prop := ∃ c : ℤ, ∀ i j,
  M i j = k*(1 : Mat p) i j + c

omit [Fact p.Prime] in
theorem scalar.tr {k : ℤ} (h : scalar M k) : scalar Mᵀ k := by
  obtain ⟨c,h⟩ := h
  refine ⟨c,fun i j => ?_⟩
  simp only [transpose_apply,h,Matrix.one_apply,eq_comm]

theorem scalar.prod {k : ℤ} (h : scalar M k) (N : Mat p) :
    test (M*N) = k*test N := by
  obtain ⟨c,h⟩ := h
  have e (i : ZMod p) : (M*N) i 0 = k*N i 0 + c*∑ j, N j 0 := by
    rw [Matrix.mul_apply]
    simp only [h,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    rw [← Matrix.mul_apply,one_mul]
  simp only [test,e,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,ZMod.card]
  ring

theorem scalar.eval {k : ℤ} (h : scalar M k) : test M = k*(p-1 : ℤ) := by
  simpa only [Matrix.mul_one,test_one] using h.prod 1

theorem rigid (hm : cyclic M) (h : tied M σ σ) (bad : ¬linearMove σ) : ∃ k, scalar M k := by
  refine ⟨M 0 0 - M 0 1,M 0 1,fun i j => ?_⟩
  have e (x y : ZMod p) : M 0 (σ y - σ x) = M 0 (y-x) := by
    rw [← hm.entry,← hm.entry,h x y]
  rw [hm.entry i j,Matrix.one_apply]
  split
  · next q => rw [q,sub_self,mul_one,sub_add_cancel]
  · next q =>
    rw [mul_zero,zero_add]
    exact PrimeMotion.oneColour (M 0) bad e (sub_ne_zero.mpr (Ne.symm q)) one_ne_zero

end Cells
end NutBlocks
end
end

section
noncomputable section
open Finset Matrix
open scoped Matrix
namespace NutBlocks.Cells

variable {p : ℕ} [Fact p.Prime]

theorem norm_word (M U T : Mat p) (m : cyclic M) (u : cyclic U) (t : cyclic T) :
    (M*U*Tᵀ)*(M*U*Tᵀ)ᵀ = (M*Mᵀ)*((T*Tᵀ)*(U*Uᵀ)) := by
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  have b : cyclic (U*Tᵀ*T*Uᵀ) := ((u.mul t.tr).mul t).mul u.tr
  simp only [← mul_assoc]
  rw [show M*U*Tᵀ*T*Uᵀ = M*(U*Tᵀ*T*Uᵀ) by simp only [mul_assoc],
      mul_assoc M (U*Tᵀ*T*Uᵀ) Mᵀ,b.commute m.tr]
  rw [mul_assoc U Tᵀ T,t.tr.commute t,u.commute (t.mul t.tr)]
  simp only [mul_assoc]

theorem tiny {a : ℕ} (ha : 0 < a) (hp : a < p) {k : ℤ}
    (h : k*((p:ℤ)-1) = (a:ℤ)*(p-a)) (sq : IsSquare k) :
    a = 1 ∨ a = p-1 := by
  obtain ⟨d,rfl⟩ := sq
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have eq : (p:ℤ) ∣ ((a:ℤ)-d)*(a+d) := by
    refine ⟨(a:ℤ)-d*d,?_⟩
    linear_combination h
  by_contra! ne
  have h1 : 1 < (a:ℤ) := by omega
  have h2 : 1 < (p:ℤ) - a := by omega
  have low : d*d ≤ (a:ℤ) := by
    apply le_of_mul_le_mul_right _ (show (0:ℤ)<p-1 by omega)
    rw [h]
    exact mul_le_mul_of_nonneg_left (by omega) (by omega)
  have up : d*d ≤ (p:ℤ)-a := by
    apply le_of_mul_le_mul_right _ (show (0:ℤ)<p-1 by omega)
    rw [h,mul_comm (a:ℤ)]
    exact mul_le_mul_of_nonneg_left (by omega) (by omega)
  have b1 : -((a:ℤ)) < d ∧ d < a := by
    constructor <;> nlinarith
  have b2 : -((p:ℤ)-a) < d ∧ d < (p:ℤ)-a := by
    constructor <;> nlinarith
  rcases pr.dvd_or_dvd eq with hh|hh
  · have := Int.le_of_dvd (show 0 < (a:ℤ)-d by omega) hh
    omega
  · have := Int.le_of_dvd (show 0 < (a:ℤ)+d by omega) hh
    omega

/-- Edge rows of a prime cell touching a common third cell of the same
cross valency. No isomorphism of the permutation actions is assumed. -/
theorem common {S U T : Finset (ZMod p)}
    (hs : 0 < S.card) (ls : S.card < p) (ht : 0 < T.card) (lt : T.card < p)
    (equal : U.card = T.card)
    {σ τ ρ : Equiv.Perm (ZMod p)}
    (bad : ¬linearMove σ) (m : tied (bit S) σ τ)
    (u : tied (bit U) τ ρ) (t : tied (bit T) σ ρ) :
    S.card = 1 ∨ S.card = p-1 := by
  have cs := cyclic.bit S
  have ct := cyclic.bit T
  have cu := cyclic.bit U
  obtain ⟨a,ha⟩ := rigid (cs.mul cs.tr) (m.mul m.tr) bad
  obtain ⟨b,hb⟩ := rigid (ct.mul ct.tr) (t.mul t.tr) bad
  obtain ⟨w,hw⟩ := rigid ((cs.mul cu).mul ct.tr) ((m.mul u).mul t.tr) bad
  have first := ha.eval.symm.trans (test_gram S)
  have second := hb.eval.symm.trans (test_gram T)
  have eq := hw.prod (bit S * bit U * (bit T)ᵀ)ᵀ
  rw [norm_word _ _ _ cs cu ct,ha.prod,hb.prod,test_gram,equal,← second,hw.tr.eval] at eq
  have b0 : b ≠ 0 := by
    intro z
    rw [z,zero_mul] at second
    exact (mul_ne_zero (by omega : (T.card:ℤ) ≠ 0) (by omega : (p:ℤ)-T.card ≠ 0)) second.symm
  have pp := (Fact.out : p.Prime).one_lt
  have e : a*(b*b) = w*w := by
    apply mul_right_cancel₀ (by omega : (p:ℤ)-1 ≠ 0)
    simpa only [mul_assoc] using eq
  apply tiny hs ls first
  exact IsSquare.of_mul_right (mul_ne_zero b0 b0) ⟨w,e⟩ (IsSquare.mul_self _)

end NutBlocks.Cells
end
end

section
noncomputable section
open Finset
namespace NutBlocks
namespace PrimeMotion

variable {p : ℕ} [Fact p.Prime]

theorem of_conjugate {α β : Equiv.Perm (ZMod p)}
    (comm : ∀ x, α (x+1) = β (α x)) (ha : linearMove β) : linearMove α := by
  obtain ⟨a,b,_,hb⟩ := ha
  have shift (t : ZMod p) : β t ≠ t := by
    obtain ⟨x,rfl⟩ := α.surjective t
    rw [← comm]
    exact α.injective.ne (by simp)
  have a1 : a = 1 := by
    by_contra h
    have hn := sub_ne_zero.mpr (Ne.symm h)
    have eq := mul_div_cancel₀ b hn
    apply shift (b / (1-a))
    rw [hb]
    linear_combination -eq
  subst a
  have hn : b ≠ 0 := by
    simpa [hb] using shift 0
  refine ⟨b,α 0,hn,?_⟩
  have iter (k : ℕ) : α (k:ZMod p) = b*(k:ZMod p)+α 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.cast_succ,comm,hb,ih]
        ring
  exact fun x => by simpa using iter x.val

variable {S : Finset (ZMod p)}

theorem step (lt : S.card < p) {x y a b c d : ZMod p}
    (hx : x ∈ S) (hc : c ≠ 0)
    (fix : ∀ i j, c*j+d - (a*i+b) ∈ S ↔ j-i ∈ S)
    (endpt : c*x+d - (a*0+b) = y) :
    ∃ u v, u ≠ 0 ∧ permutes S u v ∧ u*x+v = y := by
  have ac : c = a := by
    by_contra h
    have full : S = univ := by
      refine eq_univ_of_forall (fun z => ?_)
      let t := (z-c*x-d+b)/(c-a)
      have e : (c-a)*t = z-c*x-d+b := mul_div_cancel₀ _ (sub_ne_zero.mpr h)
      have w := (fix t (x+t)).mpr (by simpa using hx)
      rwa [show c*(x+t)+d-(a*t+b)=z by linear_combination e] at w
    rw [full,card_univ,ZMod.card] at lt
    exact lt_irrefl _ lt
  subst a
  refine ⟨c,d-b,hc,fun z => ?_,?_⟩
  · simpa only [mul_zero,zero_add,sub_zero,add_sub_assoc] using fix 0 z
  · simpa only [mul_zero,zero_add,add_sub_assoc] using endpt

/-- Unordered edge transitivity allows interchanging the two prime cells. -/
def paired (S : Finset (ZMod p)) (x y : ZMod p)
    (σ τ : Equiv.Perm (ZMod p)) : Prop :=
  ((∀ i j, τ j - σ i ∈ S ↔ j-i ∈ S) ∧ τ x - σ 0 = y) ∨
  ((∀ i j, σ i - τ j ∈ S ↔ j-i ∈ S) ∧ σ 0 - τ x = y)

theorem paired_size (pos : 0 < S.card) (lt : S.card < p)
    (mv : ∀ x ∈ S, ∀ y ∈ S, ∃ σ τ, linearMove σ ∧ linearMove τ ∧ paired S x y σ τ) :
    S.card ∣ p-1 := by
  apply divides S pos lt
  intro x hx y hy
  obtain ⟨σ,τ,⟨a,b,_,f⟩,⟨c,d,hc,g⟩,m⟩ := mv x hx y hy
  unfold paired at m
  simp only [f,g] at m
  rcases m with h|h
  · exact step lt hx hc h.1 h.2
  · apply step (a:= -a) (b:= -b) (d:= -d) lt hx (neg_ne_zero.mpr hc)
    · intro i j
      rw [show -c*j+ -d-(-a*i+ -b) = a*i+b-(c*j+d) by ring]
      exact h.1 _ _
    · rw [show -c*x+ -d-(-a*0+ -b) = a*0+b-(c*x+d) by ring]
      exact h.2

end PrimeMotion
end NutBlocks
end
end

section
noncomputable section
open Classical Finset
namespace NutBlocks.Board
namespace Numbering

variable {I A B : Type} {D : Board I A B} {p : ℕ} [Fact p.Prime] (N : D.Numbering p)

def vertex (a : A) (i : ZMod p) := (N.left a i,a)
def innerSteps (a d : A) := univ.filter fun i => D.L (N.vertex a 0) (N.vertex d i)
def links (a : A) (b : B) := univ.filter fun i => D.C (N.vertex a 0) (N.rev.vertex b i)

theorem inner (a d : A) (i j : ZMod p) :
    j-i ∈ N.innerSteps a d ↔ D.L (N.vertex a i) (N.vertex d j) := by
  let P (x : ZMod p) := D.L (N.vertex a x) (N.vertex d (j-i+x))
  have step (x : ZMod p) : P (x+1) ↔ P x := by
    simpa only [P,vertex,N.nextL,add_assoc] using
      N.motion.left (N.vertex a x) (N.vertex d (j-i+x))
  simpa only [P,sub_add_cancel,add_zero,innerSteps,mem_filter,mem_univ,true_and] using
    (walk P step i).symm

theorem outer (a : A) (b : B) (i j : ZMod p) :
    j-i ∈ N.links a b ↔ D.C (N.vertex a i) (N.rev.vertex b j) := by
  let P (x : ZMod p) := D.C (N.vertex a x) (N.rev.vertex b (j-i+x))
  have step (x : ZMod p) : P (x+1) ↔ P x := by
    have e : N.g.1 (N.rev.vertex b (j-i+x)) = N.rev.vertex b (j-i+x+1) := N.nextR _ _
    simpa only [P,e,show N.f.1 (N.vertex a x) = N.vertex a (x+1) from N.nextL _ _,add_assoc]
      using N.motion.mixed (N.vertex a x) (N.rev.vertex b (j-i+x))
  simpa only [P,sub_add_cancel,add_zero,links,mem_filter,mem_univ,true_and] using
    (walk P step i).symm

theorem inner_rev (a d : A) : (N.innerSteps a d).card = (N.innerSteps d a).card := by
  have h (x : ZMod p) : -x ∈ N.innerSteps d a ↔ x ∈ N.innerSteps a d := by
    rw [← zero_sub, N.inner d a x 0,← sub_zero x,N.inner a d 0 x,sub_zero]
    exact ⟨D.ls,D.ls⟩
  simp only [innerSteps,mem_filter,mem_univ,true_and] at h
  exact count.relabel (Equiv.neg _) h

theorem link_size [Fintype I] {c : ℕ} (u : D.Uniform c) (a : A) (b : B) :
    (N.links a b).card = c := by
  refine Eq.trans ?_ (u (N.vertex a 0) b)
  exact count.relabel (N.right b) (fun _ => Iff.rfl)

variable {u : FibrePerm I A} {v : FibrePerm I B}

def atCell (r : blocks u) (a : A) : Equiv.Perm (ZMod p) :=
  (N.left a).trans ((r.localPerm a).trans (N.left (u.2 a)).symm)

omit [Fact p.Prime] in
theorem carry (r : blocks u) (a : A) (x : ZMod p) :
    u.1 (N.vertex a x) = N.vertex (u.2 a) (N.atCell r a x) := by
  simp only [atCell,vertex,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact r.pair _ _

omit [Fact p.Prime] in
theorem carry_fix (r : blocks u) (fix : u.2 = 1) (a : A) (x : ZMod p) :
    u.1 (N.vertex a x) = N.vertex a (N.atCell r a x) := by
  exact (N.carry r a x).trans (by rw [fix]; rfl)

theorem align_inner (m : D.Motion u v) (f : u.2 = 1) (a d : A) :
    Cells.tied (Cells.bit (N.innerSteps a d)) (N.atCell m.first a) (N.atCell m.first d) := by
  intro i j
  simp only [Cells.bit,Matrix.of_apply,N.inner,← N.carry_fix m.first f,m.left _ _]

theorem align_cross (m : D.Motion u v) (f : u.2 = 1) (g : v.2 = 1) (a : A) (b : B) :
    Cells.tied (Cells.bit (N.links a b)) (N.atCell m.first a) (N.rev.atCell m.second b) := by
  intro i j
  simp only [Cells.bit,Matrix.of_apply,N.outer,← N.carry_fix m.first f,
    ← N.rev.carry_fix m.second g,m.mixed]

omit [Fact p.Prime] in
theorem distinct {a d : A} {i j : ZMod p}
    (h : N.vertex a i = N.vertex d j) : a = d ∧ i = j := by
  obtain rfl : a = d := congrArg Prod.snd h
  exact ⟨rfl,(N.left _).injective (congrArg Prod.fst h)⟩

end Numbering
end NutBlocks.Board
end
end

section
noncomputable section
open Classical Finset
namespace NutBlocks.Board.Numbering

variable {I A B : Type} {D : Board I A B} {p : ℕ} [Fact p.Prime] (N : D.Numbering p)

/-- The alternative to the matrix argument. It is only a restriction on motions
which fix every cell, on the indicated side and label. -/
def affineAt (a : A) : Prop :=
  ∀ ⦃u v⦄ (m : D.Motion u v), u.2 = 1 → v.2 = 1 → linearMove (N.atCell m.first a)

theorem expand {u : FibrePerm I A} {v : FibrePerm I B}
    (m : D.Motion u v) (a : A) (h : N.affineAt (u.2 a)) : linearMove (N.atCell m.first a) := by
  have c := (m.mul N.motion).mul m.inv
  have f : (u*N.f*u⁻¹).2 = 1 := by
    change u.2*N.f.2*u.2⁻¹ = 1
    rw [N.fixL,mul_one,mul_inv_cancel]
  have g : (v*N.g*v⁻¹).2 = 1 := by
    change v.2*N.g.2*v.2⁻¹ = 1
    rw [N.fixR,mul_one,mul_inv_cancel]
  apply PrimeMotion.of_conjugate _ (h c f g)
  intro x
  suffices e : N.vertex (u.2 a) (N.atCell m.first a (x+1)) =
    N.vertex (u.2 a) (N.atCell c.first (u.2 a) (N.atCell m.first a x)) from (N.distinct e).2
  rw [← N.carry m.first,← N.carry_fix c.first f,← N.carry m.first]
  change u.1 (N.vertex a (x+1)) = u.1 (N.f.1 (u.1.symm (u.1 (N.vertex a x))))
  rw [u.1.symm_apply_apply]
  exact congrArg u.1 (N.nextL a x).symm

theorem matrix_branch [Fintype I] [Nonempty B] {c : ℕ}
    (pos : 0 < c) (small : c < p) (reg : D.Uniform c) (a d : A)
    (he : 0 < (N.innerSteps a d).card) (lt : (N.innerSteps a d).card < p)
    (not_affine : ¬N.affineAt a) : (N.innerSteps a d).card ∣ p-1 := by
  obtain ⟨b⟩ := ‹Nonempty B›
  unfold affineAt at not_affine
  push Not at not_affine
  obtain ⟨u,v,m,f,g,bad⟩ := not_affine
  have t := N.link_size reg a b
  have eq := (N.link_size reg d b).trans t.symm
  rcases Cells.common he lt (pos.trans_eq t.symm) (t.trans_lt small) eq bad
      (N.align_inner m f a d) (N.align_cross m f g d b) (N.align_cross m f g a b) with k|k
  · rw [k]; exact one_dvd _
  · rw [k]

theorem paired {a d : A} (fa : N.affineAt a) (fd : N.affineAt d)
    (pat : D.Pattern) (x : ZMod p) (hx : x ∈ N.innerSteps a d)
    (y : ZMod p) (hy : y ∈ N.innerSteps a d) :
    ∃ σ τ, linearMove σ ∧ linearMove τ ∧ PrimeMotion.paired (N.innerSteps a d) x y σ τ := by
  simp only [innerSteps,mem_filter,mem_univ,true_and] at hx hy
  obtain ⟨u,v,m,maps⟩ := pat.left.2 hx hy
  let σ := N.atCell m.first a
  let τ := N.atCell m.first d
  have F (i j : ZMod p) :
      D.L (N.vertex (u.2 a) (σ i)) (N.vertex (u.2 d) (τ j)) ↔ j-i ∈ N.innerSteps a d := by
    rw [N.inner]
    exact (N.carry m.first a i) ▸ (N.carry m.first d j) ▸ m.left _ _
  rcases maps with ⟨r,s⟩|⟨r,s⟩
  · obtain ⟨ra,rf⟩ := N.distinct ((N.carry m.first a 0).symm.trans r)
    obtain ⟨sd,sg⟩ := N.distinct ((N.carry m.first d x).symm.trans s)
    refine ⟨σ,τ,N.expand m a (ra.symm ▸ fa),N.expand m d (sd.symm ▸ fd),Or.inl ⟨?_,?_⟩⟩
    · intro i j
      rw [N.inner]
      simpa only [ra,sd] using F i j
    · exact (congrArg₂ (· - ·) sg rf).trans (sub_zero y)
  · obtain ⟨rd,rf⟩ := N.distinct ((N.carry m.first a 0).symm.trans r)
    obtain ⟨sa,sg⟩ := N.distinct ((N.carry m.first d x).symm.trans s)
    refine ⟨σ,τ,N.expand m a (rd.symm ▸ fd),N.expand m d (sa.symm ▸ fa),Or.inr ⟨?_,?_⟩⟩
    · intro i j
      rw [N.inner]
      apply Iff.trans (Iff.intro D.ls D.ls)
      simpa only [rd,sa] using F i j
    · exact (congrArg₂ (· - ·) rf sg).trans (sub_zero y)

/-- A nonempty internal cell row either fills the entire cell or has size
dividing p−1, even if the chosen simultaneous cycle is not normal. -/
theorem divides [Fintype I] [Nonempty B] (pat : D.Pattern) {c : ℕ}
    (pos : 0 < c) (small : c < p) (reg : D.Uniform c) (a d : A)
    (he : 0 < (N.innerSteps a d).card) : (N.innerSteps a d).card ∣ p*(p-1) := by
  have bound := card_le_univ (N.innerSteps a d)
  rw [ZMod.card] at bound
  rcases bound.eq_or_lt with h|lt
  · rw [h]; exact dvd_mul_right _ _
  apply dvd_mul_of_dvd_right
  by_cases fa : N.affineAt a
  · by_cases fd : N.affineAt d
    · exact PrimeMotion.paired_size he lt (N.paired fa fd pat)
    · rw [N.inner_rev a d] at he lt ⊢
      exact N.matrix_branch pos small reg d a he lt fd
  exact N.matrix_branch pos small reg a d he lt fa

end NutBlocks.Board.Numbering
end
end

section
noncomputable section
open Classical Finset NutInc
namespace NutBlocks

/-- An unordered edge orbit is sufficient. Loops count once in a row. -/
structure Shape {A : Type} [Fintype A] (R : Rel A) (r : ℕ) : Prop where
  sym : ∀ ⦃i j⦄, R i j → R j i
  vert : ∀ i j, ∃ f : Equiv.Perm A, preserves R f ∧ f i = j
  edge : ∀ ⦃i j k l⦄, R i j → R k l → ∃ f : Equiv.Perm A, preserves R f ∧
    ((f i = k ∧ f j = l) ∨ (f i = l ∧ f j = k))
  reg : ∀ i, count (R i) = r
  pos : 0 < r

namespace Board

variable {I A B : Type} {D : Board I A B}

def shadow (D : Board I A B) : Rel A := fun a d => ∃ i j, D.L (i,a) (j,d)

theorem Motion.shadowMap {u : FibrePerm I A} {v : FibrePerm I B} (m : D.Motion u v) :
    preserves D.shadow u.2 := by
  have go {f : FibrePerm I A} {g : FibrePerm I B} (h : D.Motion f g) (a d : A)
      (r : D.shadow a d) : D.shadow (f.2 a) (f.2 d) := by
    obtain ⟨i,j,e⟩ := r
    have z := (h.left _ _).mpr e
    rw [h.first.pair,h.first.pair d] at z
    exact ⟨_,_,z⟩
  intro a d
  exact ⟨fun r => by simpa using go m.inv _ _ r,go m _ _⟩

theorem Pattern.cells [Nonempty I] (h : D.Pattern) (a d : A) :
    ∃ f : Equiv.Perm A, preserves D.shadow f ∧ f a = d := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨u,v,m,g⟩ := h.trans (i,a) (i,d)
  exact ⟨u.2,m.shadowMap,(m.first _).symm.trans (congrArg Prod.snd g)⟩

theorem Pattern.shape [Fintype A] [Nonempty I] (h : D.Pattern) :
    ∃ r, Shape D.shadow r := by
  obtain ⟨⟨i,a⟩,⟨j,d⟩,e⟩ := h.left.1
  refine ⟨count (D.shadow a),fun x y ⟨s,t,w⟩ => ⟨t,s,D.ls w⟩,h.cells,?_,?_,
    count.pos (P:=D.shadow a) (x:=d) ⟨i,j,e⟩⟩
  · rintro x y z w ⟨i,j,l⟩ ⟨k,t,r⟩
    obtain ⟨u,v,m,go⟩ := h.left.2 l r
    refine ⟨u.2,m.shadowMap,?_⟩
    rcases go with ⟨l,r⟩|⟨l,r⟩
    · exact Or.inl ⟨(m.first _).symm.trans (congrArg Prod.snd l),
        (m.first _).symm.trans (congrArg Prod.snd r)⟩
    · exact Or.inr ⟨(m.first _).symm.trans (congrArg Prod.snd l),
        (m.first _).symm.trans (congrArg Prod.snd r)⟩
  · intro s
    obtain ⟨f,p,y⟩ := h.cells s a
    exact count.relabel f (fun z => by rw [← y]; exact p s z)

variable [Fintype I] {p : ℕ} [Fact p.Prime]

def within (D : Board I A B) (x : I × A) (d : A) := count (fun j => D.L x (j,d))

theorem Motion.withinEq {u : FibrePerm I A} {v : FibrePerm I B} (m : D.Motion u v)
    (x : I × A) (d : A) : D.within x d = D.within (u.1 x) (u.2 d) := by
  apply count.relabel (m.first.localPerm d)
  intro i
  rw [← m.first.pair]
  exact m.left x _

variable (N : D.Numbering p)

theorem Numbering.rows (x : I × A) (d : A) :
    D.within x d = (N.innerSteps x.2 d).card := by
  rcases x with ⟨z,a⟩
  obtain ⟨i,rfl⟩ := (N.left a).surjective z
  symm
  apply count.relabel ((Cells.move i).trans (N.left d))
  intro j
  change D.L (N.vertex a i) (N.vertex d (j+i)) ↔ D.L (N.vertex a 0) (N.vertex d j)
  rw [← N.inner,← N.inner,add_sub_cancel_right,sub_zero]

def Load (D : Board I A B) (k : ℕ) :=
  ∀ x d, D.within x d = if D.shadow x.2 d then k else 0

include N in
theorem Numbering.load [Nonempty B] (h : D.Pattern) {c : ℕ}
    (pos : 0 < c) (small : c < p) (reg : D.Uniform c) :
    ∃ k, 0 < k ∧ k ∣ p*(p-1) ∧ D.Load k := by
  obtain ⟨x,y,e⟩ := h.left.1
  have k0 : 0 < D.within x y.2 :=
    count.pos (P:=fun j => D.L x (j,y.2)) (x:=y.1) e
  refine ⟨_,k0,?_,?_⟩
  · rw [N.rows] at k0 ⊢
    exact N.divides h pos small reg _ _ k0
  intro z d
  split
  · next s =>
    obtain ⟨i,j,r⟩ := s
    obtain ⟨u,v,m,w⟩ := h.left.2 r e
    have t : D.within z d = D.within (i,z.2) d := by rw [N.rows,N.rows]
    rw [t,m.withinEq,← show (j,d).2 = d from rfl,← m.first]
    rcases w with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]
    · rw [l,r,N.rows,N.rows,N.inner_rev]
  · next s =>
    have no (i : I) : ¬D.L z (i,d) := fun r => s ⟨z.1,i,r⟩
    simp [within,count,no]

theorem Load.total [Fintype A] {k r : ℕ} (h : D.Load k) (s : Shape D.shadow r)
    (x : I × A) : count (D.L x) = r*k := by
  rw [count.prod]
  change ∑ a, D.within x a = _
  simp only [h x,← sum_filter,sum_const,smul_eq_mul]
  exact congrArg (· * k) (s.reg x.2)

end Board
end NutBlocks
end
end

section
noncomputable section
open Classical Finset NutInc Nut19
namespace NutBlocks

variable {X : Type} [Fintype X] {R : Rel X} {r : ℕ}

theorem Shape.sumZero (s : Shape R r) (f : X → ℝ) (h : ∀ x, row R f x = 0) :
    ∑ i, f i = 0 := by
  have eq : ∑ i, row R f i = (r:ℝ)*∑ i, f i := by
    simp only [row]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro j _
    have e : (fun i => R i j) = R j := funext fun i => propext ⟨fun h => s.sym h,fun h => s.sym h⟩
    rw [count.cast (fun i => R i j),e,s.reg]
  simp only [h,sum_const_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (by exact_mod_cast s.pos.ne')

namespace Board
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] {D : Board I A B}

theorem reverse_kernel (f : V I B A → ℝ) (h : InAdjKernel D.rev.graph f) :
    InAdjKernel D.graph (fun x => f x.swap) := by
  intro x
  apply Eq.trans _ (h x.swap)
  apply Fintype.sum_equiv (Equiv.sumComm _ _)
  intro y
  cases x <;> cases y <;> rfl

theorem revNut (h : IsNut D.graph) : IsNut D.rev.graph := by
  obtain ⟨⟨x⟩,f,nz,k⟩ := h
  refine ⟨⟨x.swap⟩,fun y => f y.swap,fun _ => nz _,fun v => ?_⟩
  constructor
  · intro m
    obtain ⟨a,h⟩ := (k _).mp (reverse_kernel _ m)
    exact ⟨a,fun z => by simpa only [Sum.swap_swap] using h z.swap⟩
  · rintro ⟨a,ha⟩
    have e := (k (fun z => a*f z)).mpr ⟨a,fun _ => rfl⟩
    rw [show v = fun z => a*f z.swap from funext ha]
    exact reverse_kernel (D:=D.rev) _ e

theorem fibre_sum (P : I × A → Prop) (f : A → ℝ) :
    (∑ z, if P z then f z.2 else 0) =
      ∑ a, (count (fun i => P (i,a)):ℝ)*f a := by
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl (fun a _ => count.cast (fun i => P (i,a)) (f a))

theorem supported {k c : ℕ} (h : D.Load k) (reg : D.rev.Uniform c)
    (s : Shape D.shadow r) (f : A → ℝ) (z : ∀ i, row D.shadow f i = 0) :
    InAdjKernel D.graph (Sum.elim (fun x => f x.2) (fun _ => 0)) := by
  rintro (x|x) <;> rw [Fintype.sum_sum_type]
  · change (∑ j, if D.L x j then f j.2 else 0) +
      (∑ i, if D.C x i then (0:ℝ) else 0) = 0
    rw [fibre_sum]
    simp only [ite_self,sum_const_zero,add_zero]
    change ∑ a, (D.within x a:ℝ)*f a = 0
    apply Eq.trans _ (mul_eq_zero_of_right (k:ℝ) (z x.2))
    rw [row,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [h x a]; split <;> simp
  · change (∑ j, if D.rev.C x j then f j.2 else 0) +
      (∑ i, if D.R x i then (0:ℝ) else 0) = 0
    rw [fibre_sum]
    simp only [ite_self,sum_const_zero,add_zero]
    change ∑ a, (D.rev.across x a:ℝ)*f a = 0
    simp only [reg x,← mul_sum,s.sumZero f z,mul_zero]

theorem nonsingular [Nonempty I] [Nonempty B] {k c : ℕ} (h : D.Load k)
    (reg : D.rev.Uniform c) (s : Shape D.shadow r) (nut : IsNut D.graph) :
    faithful D.shadow := by
  obtain ⟨_,w,nz,span⟩ := nut
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨b⟩ := ‹Nonempty B›
  intro f z a
  obtain ⟨x,hx⟩ := (span _).mp (supported h reg s f z)
  have zero : x = 0 := (mul_eq_zero.mp (show x*w (.inr (i,b)) = 0 from
    (hx (.inr (i,b))).symm)).resolve_right (nz _)
  exact (hx (.inl (i,a))).trans (by rw [zero,zero_mul])

theorem primeData [Nonempty I] [Nonempty A] [Nonempty B] {p : ℕ} [Fact p.Prime]
    (h : D.Pattern) (nut : IsNut D.graph) (odd : Odd (Fintype.card (V I A B)))
    (hi : Fintype.card I = p) (ma : Fintype.card A < p) (mb : Fintype.card B < p)
    (cop : Nat.Coprime (Fintype.card A) (Fintype.card B)) :
    ∃ c r s a b, 0<c ∧ c<p ∧ D.Uniform c ∧ D.rev.Uniform c ∧
      Shape D.shadow r ∧ faithful D.shadow ∧ Shape D.rev.shadow s ∧ faithful D.rev.shadow ∧
      0<a ∧ 0<b ∧ a ∣ p-1 ∧ b ∣ p-1 ∧ D.Load a ∧ D.rev.Load b ∧
      r*s*(a*b) = Fintype.card A*Fintype.card B*(c*c) := by
  have pp : p.Prime := Fact.out
  have ca := pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt Fintype.card_pos ma)
  have cb := pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt Fintype.card_pos mb)
  obtain ⟨c,u⟩ := h.uniform (by rw [Fintype.card_prod,hi]; exact cb.mul_left cop)
  obtain ⟨d,v⟩ := h.rev.uniform (by rw [Fintype.card_prod,hi]; exact ca.mul_left cop.symm)
  obtain rfl : c=d := u.eq v
  obtain ⟨pos,small⟩ := proper h nut odd u v
  rw [hi] at small
  obtain ⟨N⟩ := numbering h hi ma mb pos small u v
  obtain ⟨a,pa,da,la⟩ := N.load h pos small u
  obtain ⟨b,pb,db,lb⟩ := N.rev.load h.rev pos small v
  obtain ⟨r,sr⟩ := h.shape
  obtain ⟨s,ss⟩ := h.rev.shape
  obtain ⟨x⟩ := (inferInstance : Nonempty (I × A))
  obtain ⟨y⟩ := (inferInstance : Nonempty (I × B))
  have e := balance h nut odd u v x y
  rw [la.total sr x,show count (D.R y) = s*b from lb.total ss y,mul_mul_mul_comm] at e
  have cc := pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos small)
  have prime := ((ca.mul_right cb).mul_right (cc.mul_right cc)).symm
  rw [← e] at prime
  have m := prime.of_dvd_left (dvd_mul_left (a*b) (r*s))
  exact ⟨c,r,s,a,b,pos,small,u,v,sr,nonsingular la v sr nut,ss,
    nonsingular lb u ss (revNut nut),pa,pb,
    (m.of_dvd_left (dvd_mul_right a b)).dvd_of_dvd_mul_left da,
    (m.of_dvd_left (dvd_mul_left b a)).dvd_of_dvd_mul_left db,la,lb,e⟩

theorem primeBound [Nonempty I] [Nonempty A] [Nonempty B] {p : ℕ} [Fact p.Prime]
    (h : D.Pattern) (nut : IsNut D.graph) (odd : Odd (Fintype.card (V I A B)))
    (hi : Fintype.card I = p) (ma : Fintype.card A < p) (mb : Fintype.card B < p)
    (cop : Nat.Coprime (Fintype.card A) (Fintype.card B)) :
    ∃ r s, Shape D.shadow r ∧ faithful D.shadow ∧ Shape D.rev.shadow s ∧
      faithful D.rev.shadow ∧ Fintype.card A*Fintype.card B ∣ r*s*(p*(p-1))^2 := by
  obtain ⟨c,r,s,a,b,_,_,_,_,sr,hR,ss,hS,_,_,da,db,_,_,e⟩ := primeData h nut odd hi ma mb cop
  refine ⟨r,s,sr,hR,ss,hS,?_⟩
  apply dvd_trans (dvd_mul_right _ (c*c))
  rw [← e,pow_two]
  exact mul_dvd_mul_left _ (mul_dvd_mul (da.trans (dvd_mul_left ..)) (db.trans (dvd_mul_left ..)))

end Board
end NutBlocks
end
end

section
noncomputable section
open Classical Finset NutInc
open scoped Sym2
namespace NutBlocks

def dyadic (n : ℕ) := ∃ k : ℕ, n = 2^k

/-- A Sylow subgroup still acts transitively when the degree has only
the corresponding prime factor. -/
theorem sylow_trans {G X : Type} [Group G] [Fintype G] [Fintype X]
    (ρ : G →* Equiv.Perm X) (tr : ∀ x y, ∃ g, ρ g x = y)
    (size : dyadic (Fintype.card X)) (P : Sylow 2 G) (x y : X) :
    ∃ g : P, ρ g.val x = y := by
  let : MulAction G X := MulAction.compHom X ρ
  let : MulAction.IsPretransitive G X := ⟨tr⟩
  let H : Subgroup G := P
  let : MulAction H X := MulAction.compHom X (ρ.comp H.subtype)
  let F : MulAction.stabilizer H x →* MulAction.stabilizer G x :=
    { toFun := fun g => ⟨g.val.val,g.property⟩
      map_mul' := fun _ _ => rfl
      map_one' := rfl }
  have f : Function.Injective F := by
    intro a b e
    have q : (F a).val = (F b).val := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext q)
  have d := Subgroup.card_dvd_of_injective F f
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at d
  obtain ⟨k,dk⟩ := d
  have e := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  have l := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H x
  have u : Fintype.card (MulAction.orbit G x) = Fintype.card X := by
    rw [← Nat.card_eq_fintype_card,MulAction.orbit_eq_univ]
    exact (Nat.card_congr (Equiv.Set.univ X)).trans Nat.card_eq_fintype_card
  rw [u,dk] at e
  have n := H.card_mul_index
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← l,← e] at n
  have eq : Fintype.card X*k = Fintype.card (MulAction.orbit H x)*H.index := by
    apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α:=MulAction.stabilizer H x))
    rw [← mul_assoc,← mul_assoc,mul_comm _ (Fintype.card X),mul_assoc,
      mul_comm (Fintype.card (MulAction.stabilizer H x)) (Fintype.card (MulAction.orbit H x))]
    exact n.symm
  have c : Nat.Coprime H.index (Fintype.card X) := by
    rw [size.choose_spec]
    exact Nat.prime_two.coprime_pow_of_not_dvd P.not_dvd_index
  have dv := c.symm.dvd_of_dvd_mul_right
    (show Fintype.card X ∣ Fintype.card (MulAction.orbit H x)*H.index from ⟨k,eq.symm⟩)
  have ns : (MulAction.orbit H x).Nonempty := ⟨x,MulAction.mem_orbit_self _⟩
  have l' := Nat.le_of_dvd (Fintype.card_pos_iff.mpr ns.to_subtype) dv
  have whole : MulAction.orbit H x = Set.univ := by
    rw [Set.eq_univ_iff_ncard,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    exact le_antisymm (Fintype.card_le_of_injective (fun a : MulAction.orbit H x => a.val)
      Subtype.val_injective) l'
  exact (show y ∈ MulAction.orbit H x by rw [whole]; exact Set.mem_univ _)

variable {A : Type} {R : Rel A} {r : ℕ}

def autos (R : Rel A) : Subgroup (Equiv.Perm A) where
  carrier := {f | preserves R f}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {f g} hf hg i j => (hf (g i) (g j)).trans (hg _ _)
  inv_mem' := fun {f} h i j => by simpa using (h (f.symm i) (f.symm j)).symm

variable [Fintype A]

theorem Shape.noLoop (s : Shape R r) (big : 1 < r) (i : A) : ¬R i i := by
  intro h
  have eq (j : A) : R i j ↔ j = i := by
    constructor
    · intro l
      obtain ⟨f,_,e⟩ := s.edge h l
      rcases e with ⟨a,b⟩|⟨a,b⟩ <;> grind
    · rintro rfl; exact h
  have z := s.reg i
  rw [count.sum] at z
  simp [eq] at z
  omega

def Shape.graph (s : Shape R r) (big : 1 < r) : SimpleGraph A where
  Adj := R
  symm := ⟨fun _ _ h => s.sym h⟩
  loopless := ⟨s.noLoop big⟩

def Shape.edges (s : Shape R r) (big : 1 < r) : autos R →* Equiv.Perm (s.graph big).edgeSet where
  toFun f := SimpleGraph.Iso.mapEdgeSet
    (show (s.graph big) ≃g (s.graph big) from ⟨f.val,fun {i j} => f.property i j⟩)
  map_one' := by
    ext ⟨e,h⟩
    induction e using Sym2.inductionOn with
    | _ i j => rfl
  map_mul' := by
    intro g h
    ext ⟨e,h⟩
    induction e using Sym2.inductionOn with
    | _ i j => rfl

theorem Shape.edgeMove (s : Shape R r) (big : 1 < r)
    (e d : (s.graph big).edgeSet) : ∃ f, s.edges big f e = d := by
  obtain ⟨x,hx⟩ := e
  obtain ⟨y,hy⟩ := d
  induction x using Sym2.inductionOn with
  | _ i j =>
    induction y using Sym2.inductionOn with
    | _ k l =>
      obtain ⟨g,hg,h⟩ := s.edge (i:=i) (j:=j) (k:=k) (l:=l) hx hy
      exact ⟨⟨g,hg⟩,Subtype.ext ((Sym2.eq.trans Sym2.rel_iff).mpr h)⟩

theorem Shape.edgeCard (s : Shape R r) (big : 1 < r)
    (m : dyadic (Fintype.card A)) (d : dyadic r) :
    dyadic (Fintype.card (s.graph big).edgeSet) := by
  have e := (s.graph big).two_mul_card_edgeFinset
  change 2 * _ = count (fun x : A × A => R x.1 x.2) at e
  have g : count (fun x : A × A => R x.1 x.2) = Fintype.card A * r := by
    rw [count.sum,Fintype.sum_prod_type]
    simp_rw [← count.sum (R _),s.reg]
    simp
  rw [SimpleGraph.edgeFinset,Set.toFinset_card] at e
  rw [m.choose_spec,d.choose_spec,← pow_add] at g
  have e' := e.trans g
  obtain ⟨k,_,h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show Fintype.card (s.graph big).edgeSet ∣ 2^(m.choose+d.choose) from
      ⟨2,by rw [mul_comm]; exact e'.symm⟩)
  exact ⟨k,h⟩

end NutBlocks
end
end
