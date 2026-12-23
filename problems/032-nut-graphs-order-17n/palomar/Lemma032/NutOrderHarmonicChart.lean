module

public import Lemma032.NutOrderCoordinates

@[expose] public section

section
/-! Count harmonic functions by recording a box at each vertex
and the exact value at a single vertex. -/
noncomputable section
open Classical
namespace NutPrime.PolyAction

variable {W : Type} [Fintype W] {G : SimpleGraph W} {p b D : ℕ} [Fact p.Prime]

private theorem bin_eq {u v : ℕ} (eq : b*u/p=b*v/p) :
    (↑u-(v:ℤ))*b ≤ (p:ℤ) := by
  have a : b*u < b*v+p := by
    have c := Nat.lt_div_mul_add (a:=b*u) (Fact.out : p.Prime).pos
    rw [eq] at c
    exact c.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self _ _) p)
  have z : (b:ℤ)*u < (b:ℤ)*v+p := by exact_mod_cast a
  linarith

theorem upper_count (p : ℕ) [Fact p.Prime] (o : W) (c : Irred G) (maxD : within G D)
    (margin : 2*D<b) :
    Nat.card {h : W → ZMod p // Flat G h} ≤ p*b^Fintype.card W := by
  have pp := (Fact.out : p.Prime).pos
  let bin (x : ZMod p) : Fin b := ⟨b*x.val/p, by
    exact (Nat.div_lt_iff_lt_mul pp).mpr (Nat.mul_lt_mul_of_pos_left x.val_lt (by omega))⟩
  let f := fun h : {h : W → ZMod p // Flat G h} =>
    (h.val o,fun v => bin (h.val v))
  have inj : Function.Injective f := by
    rintro ⟨h,u⟩ ⟨g,v⟩ e
    have root : h o = g o := congrArg Prod.fst e
    apply Subtype.ext
    funext x
    apply sub_eq_zero.mp
    refine Eq.trans (bounds c maxD (k:=1) (b:=b) (by omega) (u.sub v) ?_ x o)
      (sub_eq_zero.mpr root)
    intro y
    have eq : b*(h y).val/p=b*(g y).val/p :=
      congrArg Fin.val (congrFun (congrArg Prod.snd e) y)
    refine ⟨(↑(h y).val:ℤ) - (g y).val,by simp,?_⟩
    rw [Nat.cast_one,one_mul,← abs_of_nonneg (Int.natCast_nonneg b),←abs_mul,abs_le]
    exact ⟨by linarith [bin_eq eq.symm],bin_eq eq⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card,Fintype.card_fun,
    Fintype.card_fin] using Nat.card_le_card_of_injective f inj

private theorem square_lt {p : ℕ} (h : 5 ≤ p) : p^2 < 2^p := by
  induction p, h using Nat.le_induction with
  | base => decide
  | succ p h ih => rw [pow_succ 2 p]; nlinarith

theorem degree_gap {p b s d : ℕ} (five : 5 ≤ p) (big : 2*b^s < p)
    (cnt : p^(d+1) ≤ p*b^(s*p)) : d ≤ p-3 := by
  by_contra! high
  rw [pow_succ,mul_comm] at cnt
  have q := Nat.le_of_mul_le_mul_left cnt (by omega)
  have z : p^p < p^p := calc
    _ ≤ p^(2+d) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ p^2 * b^(s*p) := by rw [pow_add]; exact Nat.mul_le_mul_left _ q
    _ ≤ 2^p * b^(s*p) := Nat.mul_le_mul_right _ (square_lt five).le
    _ = (2*b^s)^p := by rw [mul_pow,pow_mul]
    _ < p^p := Nat.pow_lt_pow_left big (by omega)
  exact z.false

end NutPrime.PolyAction
end
end

section
/-! Finite differences of the rail polynomials and their functions.
The characteristic exceeds the degrees used in the descent. -/
noncomputable section
open Finset Polynomial NutBlocks
namespace NutPrime.PolyAction
variable {p : ℕ}

def delta (A : (ZMod p)[X]) := taylor 1 A - A

theorem delta_const {A : (ZMod p)[X]} (d : A.natDegree=0) : delta A = 0 := by
  rw [eq_C_of_natDegree_eq_zero d,delta,taylor_C,sub_self]

theorem delta_small (A : (ZMod p)[X]) : (delta A).natDegree ≤ A.natDegree := by
  exact (natDegree_sub_le (taylor 1 A) A).trans (by rw [natDegree_taylor,max_self])

/-- Differentiate the difference to reduce to the preceding degree. -/
theorem delta_exact [Fact p.Prime] (A : (ZMod p)[X]) (small : A.natDegree < p)
    (pos : A.natDegree ≠ 0) :
    (delta A).natDegree = A.natDegree-1 ∧ delta A ≠ 0 := by
  by_cases one : A.natDegree = 1
  · have lin : A = C (A.coeff 0) + C (A.coeff 1)*X := by
      simpa [sum_range_succ] using A.as_sum_range_C_mul_X_pow' (by omega : A.natDegree < 2)
    have eq : delta A = C (A.coeff 1) := by
      unfold delta
      conv_lhs => rw [lin,map_add,taylor_C,taylor_mul,taylor_C,taylor_X,C_1]
      ring
    rw [eq,natDegree_C,one]
    refine ⟨rfl,C_ne_zero.mpr ?_⟩
    rw [← one]
    exact leadingCoeff_ne_zero.mpr (by rintro rfl; exact pos natDegree_zero)
  have d := harmonic.diff_degree pos small
  have lt : A.derivative.natDegree < A.natDegree := by omega
  obtain ⟨u,v⟩ := delta_exact A.derivative (lt.trans small) (by omega)
  have eq : (delta A).derivative = delta A.derivative := by
    simp only [delta,map_sub,taylor_derivative]
  have nz : (delta A).natDegree ≠ 0 :=
    fun h => v (eq.symm.trans (derivative_of_natDegree_zero h))
  have r := harmonic.diff_degree nz ((delta_small A).trans_lt small)
  rw [eq,u] at r
  exact ⟨by omega,fun h => nz (by rw [h,natDegree_zero])⟩
termination_by A.natDegree

theorem delta_degree [Fact p.Prime] (A : (ZMod p)[X]) (small : A.natDegree < p) :
    (delta A).natDegree = A.natDegree-1 := by
  by_cases z : A.natDegree=0
  · rw [delta_const z,natDegree_zero,z,Nat.zero_sub]
  exact (delta_exact A small z).1

variable {W I : Type} {G : SimpleGraph W} (T : Rails G I p)

def diff (h : W → ZMod p) (x : W) := h (T.shift 1 x) - h x

def Fits (h : W → ZMod p) (A : I → (ZMod p)[X]) : Prop :=
  ∀ i z, (A i).eval z = h (T.e (i,z))

/-- The degree bound holds after arbitrary precomposition with a graph automorphism. -/
def OrbitBound (h : W → ZMod p) (R : ℕ) : Prop :=
  ∀ (g : G ≃g G) (i : I), ∃ A : (ZMod p)[X], A.natDegree ≤ R ∧
    ∀ z, A.eval z = h (g (T.e (i,z)))

variable {T} {h : W → ZMod p} {A : I → (ZMod p)[X]} {R : ℕ}

theorem Fits.diff (e : Fits T h A) :
    Fits T (PolyAction.diff T h) (fun i => delta (A i)) := by
  intro i z
  simp only [delta,eval_sub,taylor_eval,e i,PolyAction.diff,T.go]

theorem OrbitBound.diff (l : OrbitBound T h R) :
    OrbitBound T (PolyAction.diff T h) R := by
  intro g i
  obtain ⟨a,u,s⟩ := l (g.trans (T.shift 1)) i
  obtain ⟨b,v,t⟩ := l g i
  refine ⟨a-b,(natDegree_sub_le _ _).trans (max_le u v),fun z => ?_⟩
  rw [eval_sub]
  exact congrArg₂ (· - ·) (s z) (t z)

theorem diff_flat [Fintype W] (T : Rails G I p) (a : Flat G h) : Flat G (diff T h) :=
  (a.iso (T.shift 1)).sub a

end NutPrime.PolyAction
end
end

section
/-! A degree-d harmonic restriction gives at least p^(d+1) harmonic
functions. Each finite difference supplies one more free coefficient. -/

noncomputable section
open Polynomial Function
namespace NutPrime.PolyAction

variable {W I : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ}

private abbrev upTo (T : Rails G I p) (i : I) (d : ℕ) :=
  {h : W → ZMod p // Flat G h ∧
    ∃ B : (ZMod p)[X], B.natDegree ≤ d ∧ ∀ z, B.eval z = h (T.e (i,z))}

variable [Fact p.Prime] (T : Rails G I p)

private theorem lower_zero (i : I) : p ≤ Nat.card (upTo T i 0) := by
  let c : ZMod p → upTo T i 0 := fun a =>
    ⟨fun _ => a, (by intro x; simp [lap]), C a, (natDegree_C a).le, fun _ => eval_C⟩
  have inj : Injective c := by
    intro a b e
    exact congrArg (fun h : upTo T i 0 => h.val (T.e (i,0))) e
  exact (Nat.card_zmod p).symm.trans_le (Nat.card_le_card_of_injective c inj)

variable {f : W → ZMod p} {A : (ZMod p)[X]}

private theorem lower_step (flat : Flat G f) (i : I)
    (rep : ∀ z, A.eval z = f (T.e (i,z))) (low : A.natDegree < p)
    (d : ℕ) (peak : A.natDegree = d+1) :
    Nat.card (upTo T i d) * p ≤ Nat.card (upTo T i (d+1)) := by
  have deg (B : (ZMod p)[X]) (hb : B.natDegree ≤ d) (a : ZMod p) :
      (B-C a*A).natDegree ≤ d+1 :=
    (natDegree_sub_le _ _).trans (max_le (hb.trans (Nat.le_succ d))
      ((natDegree_C_mul_le a A).trans_eq peak))
  let extend : upTo T i d × ZMod p → upTo T i (d+1) := fun u =>
    ⟨fun x => u.1.val x - u.2 * f x, u.1.property.1.sub (flat.mul u.2), by
      obtain ⟨B,hb,e⟩ := u.1.property.2
      refine ⟨B-C u.2*A,deg B hb u.2,fun z => ?_⟩
      rw [eval_sub, eval_mul, eval_C, e z, rep z]⟩
  have inj : Injective extend := by
    rintro ⟨h,a⟩ ⟨k,b⟩ eq
    have val (x : W) : h.val x - a*f x = k.val x - b*f x :=
      congrArg (fun u : upTo T i (d+1) => u.val x) eq
    obtain ⟨H,hH,eH⟩ := h.property.2
    obtain ⟨K,hK,eK⟩ := k.property.2
    have poly : H-C a*A = K-C b*A := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _
        (show Injective (fun z : ZMod p => z) from injective_id)
      · intro z
        simp only [eval_sub, eval_mul, eval_C, eH, eK, rep]
        exact val _
      · rw [ZMod.card]
        exact (max_le (deg H hH a) (deg K hK b)).trans_lt (by omega)
    have top : A.coeff (d+1) ≠ 0 := by
      rw [← peak, coeff_natDegree]
      apply leadingCoeff_ne_zero.mpr
      intro z
      rw [z, natDegree_zero] at peak
      omega
    have same := congrArg (fun B : (ZMod p)[X] => B.coeff (d+1)) poly
    simp only [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hH),
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hK), zero_sub, neg_inj] at same
    have ab : a = b := mul_right_cancel₀ top same
    subst b
    exact Prod.ext (Subtype.ext (funext fun x => sub_left_inj.mp (val x))) rfl
  have count := Nat.card_le_card_of_injective extend inj
  rw [Nat.card_prod, Nat.card_zmod] at count
  exact count

private theorem lower_rail (flat : Flat G f) (i : I)
    (rep : ∀ z, A.eval z = f (T.e (i,z))) (low : A.natDegree < p)
    (d : ℕ) (peak : A.natDegree = d) : p^(d+1) ≤ Nat.card (upTo T i d) := by
  induction d generalizing f A with
  | zero => simpa only [zero_add, pow_one] using lower_zero T i
  | succ d ih =>
    have e (z) : (delta A).eval z = diff T f (T.e (i,z)) := by
      rw [delta, eval_sub, taylor_eval, rep, rep, diff, T.go]
    have u : (delta A).natDegree = d := by rw [delta_degree _ low]; omega
    have prev := ih (f:=diff T f) (A:=delta A) (diff_flat T flat) e (by omega) u
    rw [pow_succ]
    exact (Nat.mul_le_mul_right p prev).trans (lower_step T flat i rep low d peak)

theorem lower_count (flat : Flat G f) (i : I) {A : (ZMod p)[X]}
    (rep : ∀ z, A.eval z = f (T.e (i,z))) (low : A.natDegree < p) :
    p^(A.natDegree + 1) ≤ Nat.card {h : W → ZMod p // Flat G h} := by
  let forget : upTo T i A.natDegree → {h : W → ZMod p // Flat G h} :=
    fun h => ⟨h.val,h.property.1⟩
  have inj : Injective forget := fun _ _ e => Subtype.ext (congrArg (fun h : {g : W → ZMod p // Flat G g} => h.val) e)
  exact (lower_rail T flat i rep low A.natDegree rfl).trans
    (Nat.card_le_card_of_injective forget inj)

end NutPrime.PolyAction
end
end

section
/-! Interpolation on a prime field without a permutation hypothesis. -/
noncomputable section
open Finset Polynomial
namespace NutPrime.PolyAction

theorem interpolate {p : ℕ} [Fact p.Prime] (v : ZMod p → ZMod p) :
    ∃ A : (ZMod p)[X], A.natDegree < p ∧ ∀ z, A.eval z = v z := by
  have pp : p.Prime := Fact.out
  have l := pp.two_le
  let F := fun i : ZMod p => C (v i) * (1 - (X - C i)^(p-1))
  refine ⟨∑ i, F i,?_,?_⟩
  · apply lt_of_le_of_lt _ (show p-1 < p by omega)
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_mul_le).trans
    rw [natDegree_C,zero_add]
    apply (natDegree_sub_le _ _).trans
    simp
  intro z
  rw [eval_finsetSum,sum_eq_single z]
  · simp [F,zero_pow (show p-1 ≠ 0 by omega)]
  · intro i _ ne
    simp [F,ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr (Ne.symm ne))]
  · simp

end NutPrime.PolyAction
end
end

section
/-! The fixed functions determine how the maximal degree propagates
from one rail to all the others. -/
noncomputable section
open Polynomial
namespace NutPrime.PolyAction
variable {W I : Type} {G : SimpleGraph W} {p n R : ℕ} [Fintype W]

def Rigid (T : Rails G I p) : Prop :=
  ∀ h : W → ZMod p, Flat G h → T.linearAlong h 0 → ∀ x y, h x=h y

variable [Fact p.Prime] {T : Rails G I p} {h : W → ZMod p}
variable {A : I → (ZMod p)[X]} {i : I}

theorem first_constant (fixed : Rigid T) (flat : Flat G h) (rep : Fits T h A)
    (low : ∀ j, (A j).natDegree ≤ 1) : ∀ x y, diff T h x = diff T h y := by
  apply fixed _ (diff_flat T flat)
  intro x t
  obtain ⟨⟨j,z⟩,rfl⟩ := T.e.surjective x
  have d := low j
  have small := (Fact.out : p.Prime).two_le
  have dz : (delta (A j)).natDegree = 0 := by rw [delta_degree (A j) (by omega)]; omega
  have e (u) : (delta (A j)).eval u = diff T h (T.e (j,u)) := rep.diff j u
  rw [T.go,mul_zero,add_zero,← e,← e,eq_C_of_natDegree_eq_zero dz,eval_C,eval_C]

end NutPrime.PolyAction
end
end

section
/-! Conditional mixed-moment route. Successively lower a bound valid on
all translates, without choosing a finite enumeration of automorphisms. -/
noncomputable section
open Polynomial
namespace NutPrime.PolyAction
variable {W I : Type} [Fintype W] [Fintype I] [Nonempty I] {G : SimpleGraph W}
variable {p : ℕ} [Fact p.Prime] {T : Rails G I p} {f : W → ZMod p}

theorem moment_affine (lin : T.linearAlong f 1) (flat : Flat G f) (fixed : Rigid T)
    (hp : 7 ≤ p) (small : Fintype.card I < p)
    (bound : ∀ h : W → ZMod p, Flat G h → ∀ i : I,
      ∃ A : (ZMod p)[X], A.natDegree ≤ p-3 ∧ ∀ z, A.eval z = h (T.e (i,z)))
    (moment : ∀ {R : ℕ}, T.linearAlong f 1 → Flat G f → Rigid T → 7 ≤ p →
      Fintype.card I < p → ∀ g : G ≃g G, OrbitBound T (fun x => f (g x)) R →
      ∀ {A : I → (ZMod p)[X]}, Fits T (fun x => f (g x)) A →
      (∀ j, (A j).natDegree ≤ R) → ∀ i, (A i).natDegree=R → R ≤ p-3 → R ≤ 1) :
    Affine G f := by
  have descend (R : ℕ) : R ≤ p-3 → OrbitBound T f R → OrbitBound T f 1 := by
    induction R with
    | zero =>
      intro _ cap g i
      obtain ⟨A,d,e⟩ := cap g i
      exact ⟨A,by omega,e⟩
    | succ n ih =>
      intro cut cap
      by_cases z : n=0
      · subst n; exact cap
      apply ih (by omega)
      intro g i
      choose A d e using cap g
      refine ⟨A i,?_,e i⟩
      by_contra! high
      have peak : (A i).natDegree = n+1 := by have := d i; omega
      have act : OrbitBound T (fun x => f (g x)) (n+1) := fun u => cap (u.trans g)
      have rep : Fits T (fun x => f (g x)) A := e
      have bad := moment lin flat fixed hp small g act rep d i peak cut
      omega
  have low := descend (p-3) le_rfl (fun g => bound _ (flat.iso g))
  intro g
  choose A d e using low g
  have rep : Fits T (fun x => f (g x)) A := e
  have constant := first_constant fixed (flat.iso g) rep d
  obtain ⟨i⟩ := ‹Nonempty I›
  let y := T.e (i,0)
  let u := diff T (fun x => f (g x)) y
  let l := fun x => f (g x) - u*f x
  have inv : T.linearAlong l 0 := by
    apply Rails.fixed_step (a:=1) one_ne_zero
    intro x
    have step : f (g (T.shift 1 x)) - f (g x) = u := constant x y
    unfold l
    rw [lin x 1,one_mul]
    linear_combination step
  have same := fixed l ((flat.iso g).sub (flat.mul u)) inv
  have rel (x) : f (g x) = u*f x+l y := by
    have a : f (g x) - u*f x = l y := same x y
    exact (sub_eq_iff_eq_add.mp a).trans (add_comm _ _)
  refine ⟨u,l y,fun z => ?_,rel⟩
  have all (x : W) : f x = l y := by
    obtain ⟨v,rfl⟩ := g.surjective x
    rw [rel,z,zero_mul,zero_add]
  have q := lin y 1
  rw [all,all,one_mul] at q
  exact one_ne_zero (add_eq_left.mp q.symm)

end NutPrime.PolyAction
end
end

section
/-! The highest coefficient is common to all rails. Descending to the
remainder degree retains a nonzero coefficient even at degree zero. -/

noncomputable section
open Polynomial
namespace NutPrime.PolyAction

variable {p n r R : ℕ} [Fact p.Prime]

private theorem delta_detect {A B : (ZMod p)[X]} (small : n+1 < p)
    (ha : A.natDegree ≤ n+1) (hb : B.natDegree ≤ n+1)
    (eq : (delta A).coeff n = (delta B).coeff n) : A.coeff (n+1) = B.coeff (n+1) := by
  apply sub_eq_zero.mp
  rw [← coeff_sub]
  by_contra nz
  have top := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_sub_le A B).trans (max_le ha hb)) nz
  obtain ⟨d, ne⟩ := delta_exact (A-B) (by omega) (by omega)
  have e : delta (A-B) = delta A - delta B := by
    unfold delta
    rw [map_sub, sub_sub_sub_comm (taylor 1 A) (taylor 1 B) A B]
  apply leadingCoeff_ne_zero.mpr ne
  rw [← coeff_natDegree, show (delta (A-B)).natDegree = n by omega,
    e, coeff_sub, eq, sub_self]

variable {W I : Type} [Fintype W] {G : SimpleGraph W} {T : Rails G I p}
  {h : W → ZMod p} {A : I → (ZMod p)[X]}

theorem common_coeff (fixed : Rigid T) (flat : Flat G h) (rep : Fits T h A)
    (small : n < p) (low : ∀ j, (A j).natDegree ≤ n) (i j : I) :
    (A i).coeff n = (A j).coeff n := by
  induction n generalizing h A with
  | zero =>
    have lin : T.linearAlong h 0 := by
      intro x t
      obtain ⟨⟨l,z⟩,rfl⟩ := T.e.surjective x
      have d := Nat.eq_zero_of_le_zero (low l)
      rw [T.go, mul_zero, add_zero, ← rep l (z+t), ← rep l z,
        eq_C_of_natDegree_eq_zero d, eval_C, eval_C]
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, rep i 0, rep j 0]
    exact fixed h flat lin _ _
  | succ n ih =>
    apply delta_detect small (low i) (low j)
    apply ih (h:=diff T h) (A:=fun l => delta (A l)) (diff_flat T flat) rep.diff (by omega)
    intro l
    change (delta (A l)).natDegree ≤ n
    rw [delta_degree _ ((low l).trans_lt small)]
    have := low l
    omega

theorem moment_lower {n : ℕ} {h : W → ZMod p} {A : I → (ZMod p)[X]} (flat : Flat G h) (rep : Fits T h A) (bound : OrbitBound T h R)
    (small : n < p) (target : r ≤ n) (low : ∀ j, (A j).natDegree ≤ n)
    (i : I) (nz : (A i).coeff n ≠ 0) :
    ∃ (q : W → ZMod p) (Q : I → (ZMod p)[X]), Flat G q ∧ Fits T q Q ∧
      OrbitBound T q R ∧ (∀ j, (Q j).natDegree ≤ r) ∧ (Q i).coeff r ≠ 0 := by
  by_cases stop : r = n
  · subst r
    exact ⟨h,A,flat,rep,bound,low,nz⟩
  have peak := natDegree_eq_of_le_of_coeff_ne_zero (low i) nz
  obtain ⟨d, ne⟩ := delta_exact (A i) (by omega) (by omega)
  have nz' : (delta (A i)).coeff (n-1) ≠ 0 := by
    rw [← show (delta (A i)).natDegree = n-1 by omega, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr ne
  exact moment_lower (n:=n-1) (diff_flat T flat) rep.diff bound.diff (by omega) (by omega)
    (fun j => (delta_degree _ ((low j).trans_lt small)).trans_le
      (Nat.sub_le_sub_right (low j) 1)) i nz'
termination_by n
decreasing_by omega

end NutPrime.PolyAction
end
end

section
/-! Summation over a prime field detects the coefficient in degree p-1. -/

noncomputable section
open Finset Polynomial
namespace NutPrime.PolyAction

variable {p R k r : ℕ}

theorem moment_split (hp : 7 ≤ p) (two : 2 ≤ R) (cut : R ≤ p-3) :
    ∃ k r : ℕ, k*R+r = p-1 ∧ r < R ∧ k+R < p-1 := by
  let k := (p-1)/R
  let r := (p-1)%R
  have div : k*R+r = p-1 := by
    rw [mul_comm, add_comm]
    exact Nat.mod_add_div _ _
  refine ⟨k,r,div,Nat.mod_lt _ (by omega),?_⟩
  have a : 2*k ≤ k*R := by rw [mul_comm]; exact Nat.mul_le_mul_left k two
  by_cases h : 2*R < p-1
  · omega
  have b : k ≤ 2 := by
    by_contra! high
    have := Nat.mul_le_mul_right R (show 3 ≤ k by omega)
    omega
  by_cases h' : k ≤ 1
  · omega
  have := Nat.mul_le_mul_right R (show 2 ≤ k by omega)
  omega

variable [Fact p.Prime]

private theorem sum_top_power : (∑ z : ZMod p, z^(p-1)) = -1 := by
  have pos := (Fact.out : p.Prime).two_le
  have e (z : ZMod p) : z^(p-1) = 1 - (if z=0 then 1 else 0) := by
    by_cases h : z=0
    · rw [h, ite_eq_left rfl, sub_self, zero_pow (by omega)]
    rw [ite_eq_right h, sub_zero, ZMod.pow_card_sub_one_eq_one h]
  simp only [e, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, sum_ite_eq', mem_univ, ite_true, zero_sub]

theorem moment_eval_sum (A : (ZMod p)[X]) (low : A.natDegree ≤ p-1) :
    (∑ z : ZMod p, A.eval z) = -A.coeff (p-1) := by
  have e (z : ZMod p) : A.eval z = ∑ j ∈ range (p-1+1), A.coeff j * z^j := by
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using
      congrArg (eval z) (A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le low))
  simp_rw [e]
  rw [sum_comm, sum_range_succ]
  have lower (j : ℕ) (hj : j ∈ range (p-1)) :
      (∑ z : ZMod p, A.coeff j * z^j) = 0 := by
    have b : j < Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; exact mem_range.mp hj
    rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one (ZMod p) j b, mul_zero]
  rw [sum_eq_zero lower, zero_add, ← mul_sum, sum_top_power, mul_neg, mul_one]

theorem moment_pair (A Q : (ZMod p)[X]) (a : A.natDegree ≤ R) (b : Q.natDegree ≤ r)
    (split : k*R+r = p-1) :
    (∑ z : ZMod p, (A.eval z)^k * Q.eval z) = -(A.coeff R ^ k * Q.coeff r) := by
  have d := natDegree_pow_le_of_le k a
  have u : (A^k*Q).natDegree ≤ p-1 :=
    natDegree_mul_le.trans ((Nat.add_le_add d b).trans_eq split)
  have h := moment_eval_sum _ u
  rw [← split, coeff_mul_add_eq_of_natDegree_le d b, coeff_pow_of_natDegree_le a] at h
  simpa only [eval_mul, eval_pow] using h

theorem moment_short (b : ZMod p) (L : (ZMod p)[X]) (low : L.natDegree ≤ R)
    (gap : k+R < p-1) : (∑ z : ZMod p, (b+z)^k * L.eval z) = 0 := by
  have d : ((X + C b)^k * L).natDegree < p-1 := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_pow_X_add_C]
    omega
  have h := moment_eval_sum _ d.le
  rw [coeff_eq_zero_of_natDegree_lt d, neg_zero] at h
  simpa only [eval_mul, eval_pow, eval_add, eval_X, eval_C, add_comm _ b] using h

end NutPrime.PolyAction
end
end

section
/-! A mixed moment detects a nonlinear translate on every rail.
Changing variables back to the original chart makes the same sum vanish. -/

noncomputable section
open Finset Polynomial
namespace NutPrime.PolyAction

variable {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W} {p R k r : ℕ}
  [Fact p.Prime] {T : Rails G I p} {f h q : W → ZMod p}

private theorem moment_ne {A Q : I → (ZMod p)[X]}
    (fixed : Rigid T) (small : Fintype.card I < p)
    (flat : Flat G h) (rep : Fits T h A) (low : ∀ j, (A j).natDegree ≤ R)
    (fq : Flat G q) (rq : Fits T q Q) (lq : ∀ j, (Q j).natDegree ≤ r)
    (sp : R < p) (sr : r < p) (split : k*R+r = p-1)
    (i : I) (nz : (A i).coeff R ≠ 0) (nq : (Q i).coeff r ≠ 0) :
    (∑ x, h x ^ k * q x) ≠ 0 := by
  have pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have count : (Fintype.card I : ZMod p) ≠ 0 :=
    fun e => (Nat.not_dvd_of_pos_of_lt pos small) ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have rail (j : I) : (∑ z, h (T.e (j,z)) ^ k * q (T.e (j,z))) =
      -((A i).coeff R ^ k * (Q i).coeff r) := by
    simp only [← rep j, ← rq j]
    rw [moment_pair _ _ (low j) (lq j) split,
      common_coeff fixed flat rep sp low j i, common_coeff fixed fq rq sr lq j i]
  rw [← Equiv.sum_comp T.e, Fintype.sum_prod_type]
  simp only [rail, sum_const, card_univ, nsmul_eq_mul]
  exact mul_ne_zero count (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero k nz) nq))

private theorem moment_zero (lin : T.linearAlong f 1) (g : G ≃g G)
    (lq : OrbitBound T q R) (gap : k+R < p-1) :
    (∑ x, f (g x) ^ k * q x) = 0 := by
  have reindex : (∑ x, f (g x) ^ k * q x) = ∑ y, f y ^ k * q (g.symm y) := by
    apply Fintype.sum_equiv g.toEquiv
    intro x
    change f (g x) ^ k * q x = f (g x) ^ k * q (g.symm (g x))
    rw [g.symm_apply_apply]
  rw [reindex, ← Equiv.sum_comp T.e, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro j _
  obtain ⟨L,ld,e⟩ := lq g.symm j
  refine Eq.trans ?_ (moment_short (f (T.e (j,0))) L ld gap)
  apply sum_congr rfl
  intro z _
  rw [lin.at_level j z, mul_one, e z]

theorem moment (lin : T.linearAlong f 1) (flat : Flat G f) (fixed : Rigid T)
    (hp : 7 ≤ p) (small : Fintype.card I < p) (g : G ≃g G)
    (bound : OrbitBound T (fun x => f (g x)) R) {A : I → (ZMod p)[X]}
    (rep : Fits T (fun x => f (g x)) A) (low : ∀ j, (A j).natDegree ≤ R)
    (i : I) (peak : (A i).natDegree = R) (cut : R ≤ p-3) : R ≤ 1 := by
  by_contra! high
  obtain ⟨k,r,split,lt,gap⟩ := moment_split hp (by omega : 2 ≤ R) cut
  have sp : R < p := by omega
  have nz : (A i).coeff R ≠ 0 := by
    rw [← peak, coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro e
    rw [e, natDegree_zero] at peak
    omega
  obtain ⟨q,Q,fq,rq,bq,lq,nq⟩ :=
    moment_lower (flat.iso g) rep bound sp lt.le low i nz
  exact moment_ne fixed small (flat.iso g) rep low fq rq lq sp (lt.trans sp)
    split i nz nq (moment_zero lin g bq gap)

end NutPrime.PolyAction
end
end

section
/-! A polynomial threshold for a common affine quotient. -/
noncomputable section
open Nut19 NutDensity
namespace NutPrime
open PolyAction
variable {W I : Type} [Fintype W] {G : SimpleGraph W} {p D s : ℕ}

theorem margin (pos : 0<D) (sp : 0<s) (big : 2*(2*D+1)^s < p) :
    2*D < p ∧ 7 ≤ p ∧ s < p ∧ (2*D+1)^s < p := by
  have w : 2*D+1 ≤ (2*D+1)^s := Nat.le_self_pow (by omega) _
  have b : s < (2*D+1)^s := (Nat.lt_two_pow_self (n:=s)).trans_le
    (Nat.pow_le_pow_left (by omega) _)
  omega

variable [Fact p.Prime]

theorem polynomial_chart [Fintype I] (T : Rails G I p) (o : I) (c : Irred G)
    (maxD : within G D) (pos : 0<D) (big : 2*(2*D+1)^Fintype.card I < p) :
    ∃ f, T.linearAlong f 1 ∧ Affine G f := by
  let : Nonempty I := ⟨o⟩
  obtain ⟨_,hp,small,b⟩ := margin pos Fintype.card_pos big
  have odd : (2:ZMod p)≠0 := by
    have r := ZMod.val_natCast_of_lt (show 2<p by omega)
    intro e
    norm_num at r
    rw [e] at r
    simp at r
  obtain ⟨f,h,a⟩ := T.chart o c maxD (by omega) b odd
  have fixed : Rigid T := fun _ hh v => Rails.same_rail c maxD (by omega) b hh v
  refine ⟨f,a,moment_affine a h fixed hp small ?_ moment⟩
  intro g flat i
  obtain ⟨A,d,e⟩ := interpolate (fun z => g (T.e (i,z)))
  have cnt := (lower_count T flat i e d).trans
    (upper_count p (T.e (o,0)) c maxD (show 2*D<2*D+1 by omega))
  rw [← T.card] at cnt
  exact ⟨A,degree_gap (by omega) big cnt,e⟩

theorem poly_quotient (C : Colours G) (size : Fintype.card W=s*p) (o : Odd (Fintype.card W))
    (nut : IsNut G) (maxD : within G D) (pos : 0<D) (big : 2*(2*D+1)^s < p) :
    ∃ (I : Type) (_ : Fintype I) (T : Rails G I p) (f : W → ZMod p),
      Fintype.card I=s ∧ T.linearAlong f 1 ∧ Affine G f := by
  obtain ⟨w⟩ := nut.1
  have sp := Nat.pos_of_mul_pos_right (show 0<s*p by rw [←size]; exact Fintype.card_pos_iff.mpr nut.1)
  have lt := (margin pos sp big).1
  have dv := both_parts C size o nut maxD lt
  obtain ⟨I,fin,⟨T⟩⟩ := rails (no_cut nut) maxD (by omega : D<p) C dv
  have eq := Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos (T.card.trans size)
  obtain ⟨f,a,t⟩ := polynomial_chart T (T.e.symm w).1 (no_cut nut) maxD pos (by rwa [eq])
  exact ⟨I,fin,T,f,eq,a,t⟩

end NutPrime
end
end
