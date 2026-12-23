module

public import Lemma032.NutOrderBoards
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Tactic.Linarith

@[expose] public section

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
noncomputable section
open Classical Finset
namespace NutInc

namespace Diag

variable {n : ℕ} [NeZero n] {D E : Rel (ZMod n)} {d e : ℝ}
variable {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}

/-- A sufficient special case of Rozman and Šparl's diagonal construction. -/
structure Base (D E : Rel (ZMod n)) (d e : ℝ) : Prop where
  first : Good D d
  second : Good E e
  type : E = D ∨ E = Eq
  simple : ∀ i, ¬D i i
  step : ∀ i, D i (i+1)

theorem bounded {I : Type} [Fintype I] {U : Rel I} {t : ℝ} (H : Good U t)
    {f : I → ℝ} {m : ℝ} (b : ∀ j, f j ≤ m) (i : I) : row U f i ≤ t*m := by
  rw [← constRow H.reg m i]
  apply sum_le_sum
  intro j _
  split <;> simp [b]

theorem tight {I : Type} [Fintype I] {U : Rel I} {t : ℝ} (H : Good U t)
    {f : I → ℝ} {m : ℝ} (b : ∀ j, f j ≤ m)
    {i : I} (a : row U f i = t*m) {j : I} (edge : U i j) : f j = m := by
  by_contra ne
  have h : row U f i < row U (fun _ => m) i := by
    apply sum_lt_sum
    · intro k _
      split <;> simp [b]
    · exact ⟨j,mem_univ _,by simp [edge,lt_of_le_of_ne (b _) ne]⟩
  rw [a,constRow H.reg] at h
  exact lt_irrefl _ h

theorem uniform (o : Odd n) (C : Base D E d e)
    (x : ZMod n → ℝ) (h : ∀ i, row E (row D x) i = e*(d*x i)) :
    ∀ i j, x i = x j := by
  obtain ⟨a,_,m⟩ := univ.exists_max_image x univ_nonempty
  have hi (i : ZMod n) : x i ≤ x a := m i (mem_univ i)
  have go (i j k : ZMod n) (u : E i j) (v : D j k) (top : x i = x a) : x k = x a := by
    have eq := tight C.second (bounded C.first hi) ((h i).trans (by rw [top])) u
    exact tight C.first hi eq v
  have step (i : ZMod n) (top : x i = x a) : x (i+2) = x a := by
    rw [show i+2=i+1+1 by ring]
    rcases C.type with same|diag
    · exact go i (i+1) _ (by rw [same]; exact C.step i) (C.step _) top
    · exact go (i+1) (i+1) _ (by rw [diag]) (C.step _)
        (go i i _ (by rw [diag]) (C.step i) top)
  have walk (k : ℕ) : x (a + (k:ZMod n)*2) = x a := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]; exact step _ ih
  obtain ⟨l,hl⟩ := o
  have inverse : ((l+1:ℕ):ZMod n)*2 = 1 := by
    have hz : ((2*l+1:ℕ):ZMod n) = 0 := by rw [← hl,ZMod.natCast_self]
    push_cast at hz ⊢; linear_combination hz
  have all (i : ZMod n) : x i = x a := by
    have w := walk ((i-a)*((l+1:ℕ):ZMod n)).val
    rwa [ZMod.natCast_zmod_val,mul_assoc,inverse,mul_one,add_sub_cancel] at w
  exact fun i j => (all i).trans (all j).symm

abbrev W (n : ℕ) (A B : Type) := (ZMod n × A) ⊕ (ZMod n × B)

def adj (D E : Rel (ZMod n)) (R : Rel A) (S : Rel B) : Rel (W n A B)
  | .inl x,.inl y => times D R x y
  | .inr x,.inr y => times E S x y
  | .inl (i,_),.inr (j,_) | .inr (j,_),.inl (i,_) => i=j

def clear (E : Rel (ZMod n)) (S : Rel B) := ∀ i b, E i i → ¬ S b b

def graph (C : Base D E d e) (F : Good R r) (H : Good S s) (t : clear E S) :
    SimpleGraph (W n A B) where
  Adj := adj D E R S
  symm := by
    constructor
    rintro (⟨i,a⟩|⟨i,b⟩) (⟨j,c⟩|⟨j,g⟩) h
    · exact ⟨C.first.sym h.1,F.sym h.2⟩
    · exact h
    · exact h
    · exact ⟨C.second.sym h.1,H.sym h.2⟩
  loopless := by
    constructor
    rintro (⟨i,a⟩|⟨i,b⟩) h
    · exact C.simple i h.1
    · exact t i b h.1 h.2

end Diag

end NutInc
end
end

section
noncomputable section
open Classical Finset
namespace NutInc

namespace Diag

variable {n : ℕ} [NeZero n] {D E : Rel (ZMod n)} {d e : ℝ}
variable {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}

variable (C : Base D E d e) (F : Good R r) (H : Good S s) (t : clear E S)

def lift (A B : Type) (x y : ZMod n → ℝ) : W n A B → ℝ
  | .inl (i,_) => x i
  | .inr (i,_) => y i

theorem left (f : W n A B → ℝ) (i : ZMod n) (a : A) :
    row (graph C F H t).Adj f (.inl (i,a)) =
    row (times D R) (fun x => f (.inl x)) (i,a) + ∑ b, f (.inr (i,b)) := by
  rw [row,Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_prod_type]
  trans ∑ j, if i=j then ∑ b, f (.inr (j,b)) else 0
  · apply sum_congr rfl
    intro j _; by_cases h : i=j <;> simp [graph,adj,h]
  · simp

theorem right (f : W n A B → ℝ) (i : ZMod n) (b : B) :
    row (graph C F H t).Adj f (.inr (i,b)) =
    row (times E S) (fun y => f (.inr y)) (i,b) + ∑ a, f (.inl (i,a)) := by
  rw [row,Fintype.sum_sum_type,add_comm]
  congr 1
  rw [Fintype.sum_prod_type]
  trans ∑ j, if j=i then ∑ a, f (.inl (j,a)) else 0
  · apply sum_congr rfl
    intro j _; by_cases h : j=i <;> simp [graph,adj,h]
  · simp

theorem lrow (x y : ZMod n → ℝ) (i : ZMod n) (a : A) :
    row (graph C F H t).Adj (lift A B x y) (.inl (i,a)) =
    r * row D x i + Fintype.card B * y i := by
  rw [left,prodRow]
  simp only [lift,constRow F.reg,factor,sum_const,card_univ,nsmul_eq_mul]

theorem rrow (x y : ZMod n → ℝ) (i : ZMod n) (b : B) :
    row (graph C F H t).Adj (lift A B x y) (.inr (i,b)) =
    s * row E y i + Fintype.card A * x i := by
  rw [right,prodRow]
  simp only [lift,constRow H.reg,factor,sum_const,card_univ,nsmul_eq_mul]

theorem reduce (a : A) (b : B) (f : W n A B → ℝ)
    (h : Nut19.InAdjKernel (graph C F H t) f) : ∃ x y, f = lift A B x y := by
  have z (w : W n A B) : row (graph C F H t).Adj f w = 0 := h w
  refine ⟨fun i => f (.inl (i,a)),fun j => f (.inr (j,b)),?_⟩
  funext v
  rcases v with ⟨i,j⟩|⟨i,j⟩
  · apply flatLabels C.first F (fun p => f (.inl p)) _ a i j
    intro l u v
    have x := z (.inl (l,u))
    have y := z (.inl (l,v))
    rw [left] at x y
    exact add_right_cancel (x.trans y.symm)
  · apply flatLabels C.second H (fun p => f (.inr p)) _ b i j
    intro l u v
    have x := z (.inr (l,u))
    have y := z (.inr (l,v))
    rw [right] at x y
    exact add_right_cancel (x.trans y.symm)

def balanced (A B : Type) [Fintype A] [Fintype B] (d e r s : ℝ) : Prop :=
  d*e*r*s = Fintype.card A * (Fintype.card B : ℝ)

include C F H in
theorem paired (o : Odd n) (bal : balanced A B d e r s)
    (x y : ZMod n → ℝ)
    (l : ∀ i, r*row D x i + Fintype.card B*y i = 0)
    (r' : ∀ i, s*row E y i + Fintype.card A*x i = 0) :
    ∀ i j, x i = x j := by
  apply uniform o C
  intro i
  have rel : (fun j => r*row D x j) = fun j => (-(Fintype.card B:ℝ))*y j := by
    funext j; linarith [l j]
  have g := congrArg (fun v => row E v i) rel
  simp only [factor] at g
  apply mul_left_cancel₀ (mul_pos F.pos H.pos).ne'
  unfold balanced at bal
  linear_combination s*g - x i*bal - (Fintype.card B:ℝ)*r' i

theorem nut [Nonempty A] [Nonempty B] (o : Odd n) (bal : balanced A B d e r s) :
    Nut19.IsNut (graph C F H t) := by
  let z := lift (n:=n) A B (fun _ => -(Fintype.card B:ℝ)) (fun _ => d*r)
  have b0 : (Fintype.card B:ℝ) ≠ 0 := by positivity
  have pos := mul_pos C.first.pos F.pos
  have zero (w : W n A B) : row (graph C F H t).Adj z w = 0 := by
    unfold z
    rcases w with ⟨i,a⟩|⟨i,b⟩
    · rw [lrow,constRow C.first.reg]; ring
    · rw [rrow,constRow C.second.reg]; unfold balanced at bal; linarith
  refine ⟨inferInstance,z,?_,?_⟩
  · rintro (⟨i,a⟩|⟨i,b⟩)
    · exact neg_ne_zero.mpr b0
    · exact pos.ne'
  intro f
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    obtain ⟨x,y,rfl⟩ := reduce C F H t a b f h
    have l (i : ZMod n) := (lrow C F H t x y i a).symm.trans (h (.inl (i,a)))
    have g (i : ZMod n) := (rrow C F H t x y i b).symm.trans (h (.inr (i,b)))
    have flat : x = fun _ => x 0 := funext (fun i => paired C F H o bal x y l g i 0)
    refine ⟨-(x 0)/(Fintype.card B:ℝ),?_⟩
    rintro (⟨i,j⟩|⟨i,j⟩)
    · change x i = -(x 0)/(Fintype.card B:ℝ) * -(Fintype.card B:ℝ)
      rw [congrFun flat i,mul_neg,div_mul_cancel₀ _ b0,neg_neg]
    · change y i = -(x 0)/(Fintype.card B:ℝ)*(d*r)
      have e := l i
      rw [flat,constRow C.first.reg] at e
      rw [div_mul_eq_mul_div,eq_div_iff b0]
      linarith
  · rintro ⟨c,h⟩ w
    change row (graph C F H t).Adj f w = 0
    rw [funext h,factor,zero,mul_zero]

end Diag

end NutInc
end
end

section
noncomputable section
open Classical Finset
namespace NutInc

namespace Diag

variable {n : ℕ} [NeZero n] {D E : Rel (ZMod n)} {d e : ℝ}
variable {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}

variable (C : Base D E d e) (F : Good R r) (H : Good S s) (t : clear E S)

include C in
theorem alt {i j k l : ZMod n} (h : E i j) (g : E k l) :
    ∃ p : Equiv.Perm (ZMod n), preserves D p ∧ p i = k ∧ p j = l := by
  rcases C.type with u|u
  · rw [u] at h g; exact C.first.act h g
  · rw [u] at h g
    subst j; subst l
    obtain ⟨p,hp,pi⟩ := C.first.trans i k
    exact ⟨p,hp,pi,pi⟩

end Diag

end NutInc
end
end

section
/-! The diagonal construction, with the chosen cells retained in the statement. -/
noncomputable section
open NutInc NutInc.Diag
namespace NutBlocks

variable {n : ℕ} [NeZero n] {D E : Rel (ZMod n)} {d e : ℝ}
variable {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}

variable (C : Base D E d e) (F : Good R r) (H : Good S s) (t : clear E S)

def productBoard : Board (ZMod n) A B where
  L := times D R
  R := times E S
  C := fun x y => x.1 = y.1
  ls := fun h => ⟨C.first.sym h.1,F.sym h.2⟩
  rs := fun h => ⟨C.second.sym h.1,H.sym h.2⟩
  li := fun x h => C.simple x.1 h.1
  ri := fun x h => t x.1 x.2 h.1 h.2

theorem productMotion {p : Equiv.Perm (ZMod n)} {u : Equiv.Perm A} {v : Equiv.Perm B}
    (a : preserves D p) (b : preserves R u) (c : preserves S v) :
    (productBoard C F H t).Motion (p.prodCongr u,u) (p.prodCongr v,v) := by
  have g : preserves E p := by
    rcases C.type with w|w
    · rw [w]; exact a
    · rw [w]; exact fun _ _ => p.injective.eq_iff
  exact ⟨fun _ => rfl,fun _ => rfl,fun x y => and_congr (a _ _) (b _ _),
    fun x y => and_congr (g _ _) (c _ _),fun _ _ => p.injective.eq_iff⟩

theorem productPattern [Nonempty A] [Nonempty B] : (productBoard C F H t).Pattern := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨a',ha⟩ := F.neighbor a
  obtain ⟨b',hb⟩ := H.neighbor b
  obtain ⟨k,hk⟩ := C.second.neighbor 0
  refine ⟨⟨⟨(0,a),(0+1,a'),C.step _,ha⟩,?_⟩,⟨⟨(0,b),(k,b'),hk,hb⟩,?_⟩,
    fun x => ⟨(x.1,b),rfl⟩,fun y => ⟨(y.1,a),rfl⟩,?_⟩
  · intro x y i j f g
    obtain ⟨p,hp,px,py⟩ := C.first.act f.1 g.1
    obtain ⟨q,hq,qx,qy⟩ := F.act f.2 g.2
    exact ⟨_,_,productMotion C F H t (v:=1) hp hq (fun _ _ => Iff.rfl),
      .inl ⟨Prod.ext px qx,Prod.ext py qy⟩⟩
  · intro x y i j f g
    obtain ⟨p,hp,px,py⟩ := alt C f.1 g.1
    obtain ⟨q,hq,qx,qy⟩ := H.act f.2 g.2
    exact ⟨_,_,(productMotion C F H t (u:=1) hp (fun _ _ => Iff.rfl) hq).rev,
      .inl ⟨Prod.ext px qx,Prod.ext py qy⟩⟩
  · intro x y i j f g
    change x.1 = y.1 at f
    change i.1 = j.1 at g
    obtain ⟨p,hp,w⟩ := C.first.trans x.1 i.1
    obtain ⟨u,hu,xu⟩ := F.trans x.2 i.2
    obtain ⟨v,hv,yv⟩ := H.trans y.2 j.2
    exact ⟨_,_,productMotion C F H t hp hu hv,Prod.ext w xu,
      Prod.ext ((congrArg p f.symm).trans (w.trans g)) yv⟩

theorem productWitness [Nonempty A] [Nonempty B] (o : Odd n)
    (sum : Fintype.card A + Fintype.card B = 17) (bal : balanced A B d e r s) :
    (productBoard C F H t).Witness := by
  apply (productPattern C F H t).witness
  · rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,← mul_add,ZMod.card,sum]
    exact o.mul (by decide)
  have eq : (productBoard C F H t).graph = graph C F H t := by
    ext x y
    rcases x with ⟨_,_⟩|⟨_,_⟩ <;> rcases y with ⟨_,_⟩|⟨_,_⟩ <;> rfl
  rw [eq]
  exact nut C F H t o bal

include C F H t in
theorem byProduct [Nonempty A] [Nonempty B] (o : Odd n)
    (sum : Fintype.card A + Fintype.card B = 17) (bal : balanced A B d e r s) :
    admits n :=
  ⟨ZMod n,A,B,inferInstance,inferInstance,inferInstance,ZMod.card _,
    Fintype.card_pos,Fintype.card_pos,sum,_,productWitness C F H t o sum bal⟩

end NutBlocks
end
end

section
/-! A spanning odd cycle in the tensor product, even for noncoprime factors. -/
noncomputable section
open Classical NutInc Nut19
namespace NutBlocks

theorem pullback {X Y : Type} [Fintype X] [Fintype Y] {R : Rel Y} {r : ℝ}
    (h : Good R r) (e : X ≃ Y) : Good (fun x y => R (e x) (e y)) r := by
  let S := fun x y => R (e x) (e y)
  have lift (f : X → ℝ) (x : X) :
      row S f x = row R (fun j => f (e.symm j)) (e x) :=
    Fintype.sum_equiv e _ _ (fun i => by simp only [S,e.symm_apply_apply])
  refine ⟨fun _ _ z => h.sym z,h.pos,?_,fun i => (lift (fun _ => 1) i).trans (h.reg _),?_⟩
  · intro i j k l a b
    obtain ⟨p,hp,x,y⟩ := h.act a b
    refine ⟨e.trans (p.trans e.symm),fun i j => ?_,?_,?_⟩
    · simp only [Equiv.trans_apply,Equiv.apply_symm_apply]; exact hp _ _
    · simp [x]
    · simp [y]
  · intro f z i
    have k (y : Y) : row R (fun j => f (e.symm j)) y = 0 := by
      obtain ⟨x,rfl⟩ := e.surjective y
      exact (lift f x).symm.trans (z x)
    simpa only [e.symm_apply_apply] using h.inj _ k (e i)

namespace Snake
variable (u v : ℕ) [NeZero u] [NeZero v]

def raw (i : ℕ) : ZMod u × ZMod v :=
  (i,((i/u : ℕ):ZMod v) + ((i%u%2 : ℕ):ZMod v))

omit [NeZero v] in
theorem last : raw u v (u*v) = raw u v 0 := by
  simp [raw,Nat.mul_div_cancel_left _ (NeZero.pos u)]

omit [NeZero v] in
theorem next (o : Odd u) (i : ℕ) :
    times near near (raw u v i) (raw u v (i+1)) := by
  refine ⟨Or.inl (by simp only [raw,Nat.cast_add,Nat.cast_one]),?_⟩
  have div : (i+1)%u = (i%u+1)%u := (Nat.mod_add_mod _ _ _).symm
  have bound := Nat.mod_lt i (NeZero.pos u)
  rcases (Nat.succ_le_of_lt bound).eq_or_lt with eq|lt
  · change i%u+1 = u at eq
    rw [eq,Nat.mod_self] at div
    have f := Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero div)
    have z : i%u%2 = 0 := by have := Nat.odd_iff.mp o; omega
    exact Or.inl (by simp only [raw,div,Nat.zero_mod,z,f,Nat.cast_zero,Nat.cast_add,Nat.cast_one,
      add_zero])
  rw [Nat.mod_eq_of_lt lt] at div
  have f := Nat.succ_div_of_not_dvd (a:=i) (b:=u)
    (fun h => by have := Nat.mod_eq_zero_of_dvd h; omega)
  rcases Nat.mod_two_eq_zero_or_one (i%u) with h|h
  · have z : (i+1)%u%2 = 1 := by omega
    exact Or.inl (by simp only [raw,z,h,f,Nat.cast_zero,Nat.cast_one,add_zero])
  · have z : (i+1)%u%2 = 0 := by omega
    exact Or.inr (by simp only [raw,z,h,f,Nat.cast_zero,Nat.cast_one,add_zero])

def path : ZMod (u*v) ≃ ZMod u × ZMod v :=
  Equiv.ofBijective (fun i => raw u v i.val) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp [Fintype.card_prod,ZMod.card]⟩
    intro i j h
    have a : i.val%u = j.val%u := by
      simpa only [raw,ZMod.val_natCast] using congrArg (fun z => z.1.val) h
    have b := congrArg Prod.snd h
    simp only [raw,a,add_left_inj] at b
    have small (x : ZMod (u*v)) : x.val/u < v := by
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos u)]
      exact x.val_lt.trans_eq (Nat.mul_comm _ _)
    have eq : i.val/u = j.val/u := by
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (small i),Nat.mod_eq_of_lt (small j)] using
        congrArg ZMod.val b
    apply ZMod.val_injective (u*v)
    exact (Nat.mod_add_div i.val u).symm.trans (by rw [eq,a,Nat.mod_add_div]))

theorem advance (o : Odd u) (i : ZMod (u*v)) :
    times near near (path u v i) (path u v (i+1)) := by
  change times near near (raw u v i.val) (raw u v (i+1).val)
  rw [show (i+1).val=(i.val+1)%(u*v) by
    rw [← ZMod.val_natCast,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]]
  have e := next u v o i.val
  rcases (Nat.succ_le_of_lt i.val_lt).eq_or_lt with h|h
  · change i.val+1=u*v at h
    rw [h,Nat.mod_self]
    rwa [h,last] at e
  · rwa [Nat.mod_eq_of_lt h]

end Snake
end NutBlocks
end
end

section
noncomputable section
open Classical Finset NutInc
namespace NutBlocks

/-- A suitable connected index graph, supplied with a spanning cycle. -/
structure RingIndex {n : ℕ} [NeZero n] (D : Rel (ZMod n)) (d : ℕ) : Prop where
  good : Good D (d : ℝ)
  simple : ∀ x, ¬D x x
  step : ∀ i, D i (i+1)

namespace RingIndex

variable {n : ℕ} [NeZero n] {D : Rel (ZMod n)} {d : ℕ}

theorem both (g : RingIndex D d) : Diag.Base D D d d :=
  ⟨g.good,g.good,.inl rfl,g.simple,g.step⟩

theorem single (g : RingIndex D d) : Diag.Base D Eq d 1 :=
  ⟨g.good,diagGood _,.inr rfl,g.simple,g.step⟩

theorem field {p k : ℕ} [Fact p.Prime] (positive : 0 < k) (dvd : 2*k ∣ p-1) :
    ∃ D : Rel (ZMod p), RingIndex D (2*k) := by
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
  refine ⟨torus X,?_,fun i => by simp [torus,z],fun i => by simp [torus,o]⟩
  rw [← card]
  exact stepGood (by omega) (by omega) z neg cl

end RingIndex
end NutBlocks
end
end

section
namespace Nut19

theorem odd_cycle_zero {n : ℕ} (hn : Odd n) (f : ZMod n → ℝ)
    (h : ∀ i, f (i - 1) + f (i + 1) = 0) (i : ZMod n) : f i = 0 := by
  have step (j : ZMod n) : f (j + 2) = -f j := by
    have hj := h (j + 1)
    rw [add_sub_cancel_right, show j + 1 + 1 = j + 2 by ring] at hj
    linarith
  have walk (k : ℕ) : f (i + (k : ZMod n) * 2) = (-1 : ℝ) ^ k * f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, show i + ((k : ZMod n) + 1) * 2 = i + k * 2 + 2 by ring,
        step, ih, pow_succ]
      ring
  have closed := walk n
  rw [ZMod.natCast_self, zero_mul, add_zero, hn.neg_one_pow] at closed
  linarith
end Nut19
end

section
noncomputable section
open Classical Finset
namespace NutInc

open Nut19

variable {n : ℕ} [NeZero n]

theorem aroundRow (hn : 3≤n) (f : ZMod n → ℝ) (i : ZMod n) :
    row near f i = f (i-1) + f (i+1) := by
  have hne : i-1 ≠ i+1 := by
    intro e
    have t : (-1:ZMod n) = 1 := by linear_combination e
    have := ZMod.neg_one_eq_one_iff.mp t
    omega
  have eq (j : ZMod n) : (if near i j then f j else 0) =
      (if j=i-1 then f j else 0) + (if j=i+1 then f j else 0) := by
    have h : near i j ↔ j=i-1 ∨ j=i+1 := by
      unfold near
      rw [eq_sub_iff_add_eq,eq_comm (a:=j+1),or_comm]
    by_cases a : j=i-1 <;> by_cases b : j=i+1 <;> simp_all
  rw [row]; simp_rw [eq]; rw [sum_add_distrib]; simp

theorem oddGood (hn : 3≤n) (o : Odd n) : Good (near (n:=n)) 2 := by
  refine ⟨fun _ _ e => Or.symm e,by norm_num,fun h k => near_two h k,?_,?_⟩
  · intro i; rw [aroundRow hn]; norm_num
  · intro f h i
    apply odd_cycle_zero o f _ i
    intro j; rw [← aroundRow hn]; exact h j

end NutInc
end
end

section
noncomputable section
open NutInc Nut19
namespace NutBlocks

theorem plainCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : ZMod n) : ¬near x x := by
  have nz : (1:ZMod n) ≠ 0 := by
    intro h
    have z : (-1:ZMod n) = 1 := by simp [h]
    have := ZMod.neg_one_eq_one_iff.mp z
    omega
  rintro (e|e) <;> exact nz (add_left_cancel (e.symm.trans (add_zero x).symm))

end NutBlocks
end
end

section
/-! A degree-three label on fourteen points. The two parts are exchanged
by a polarity, so it suffices to use a single symmetric incidence matrix. -/
noncomputable section
open Finset NutInc
namespace NutBlocks.Fano
abbrev F := ZMod 7
abbrev X := Bool × F

def support (i : F) : Bool := i == 1 || i == 2 || i == 4
def line (i j : F) : Prop := support (i+j) = true
def touch : Rel X := fun x y => x.1 ≠ y.1 ∧ line x.2 y.2

theorem incident (i : F) : ∑ j : F, (if support (i+j) then 1 else 0 : ℕ) = 3 := by
  revert i; decide +kernel

theorem intersect (i j : F) : ∑ k : F, (if support (i+k) && support (k+j)
    then 1 else 0 : ℕ) = (if i=j then 3 else 1) := by
  revert i j; decide +kernel

open Classical in
theorem gram (f : F → ℝ) (i : F) :
    row line (row line f) i = 2*f i + ∑ j, f j := by
  simp only [row,ite_sum_zero]
  rw [sum_comm]
  have aux (j : F) : (∑ k, if line i k then if line k j then f j else 0 else 0) =
      (if j=i then 2*f j else 0) + f j := by
    have e := congrArg (fun n : ℕ => (n:ℝ)*f j) (intersect i j)
    simp only [Nat.cast_sum,sum_mul,Bool.and_eq_true,ite_mul,ite_and,apply_ite
      (fun n : ℕ => (n:ℝ)),Nat.cast_zero,Nat.cast_one,one_mul,zero_mul] at e
    unfold line
    refine Eq.trans ?_ (e.trans ?_)
    · apply sum_congr rfl
      intro k _
      split_ifs <;> rfl
    by_cases a : i=j
    · simp [a]; ring
    · simp [a,Ne.symm a]
  simp_rw [aux]
  rw [sum_add_distrib]
  simp

theorem nonsingular : faithful line := by
  intro f h i
  have eq (x : F) : 2*f x + ∑ j, f j = 0 := by
    rw [← gram,show row line f = fun _ => 0 from funext h]
    simp [row]
  have c (j : F) : f j = f i := by linarith [eq i,eq j]
  have q : ∑ j, f j = 7 * f i := by
    rw [show f = fun _ => f i from funext c]
    simp [F]
  linarith [eq i]

theorem atRow (f : X → ℝ) (a : Bool) (i : F) :
    row touch f (a,i) = row line (fun j => f (!a,j)) i := by
  rw [row,Fintype.sum_prod_type,Fintype.sum_bool]
  cases a <;> simp [touch,row] <;> apply sum_congr rfl <;> intro y _ <;>
    by_cases h : line i y <;> simp [h]

theorem reg : regular touch 3 := by
  rintro ⟨a,i⟩
  rw [atRow,row]
  have e := congrArg (fun k : ℕ => (k:ℝ)) (incident i)
  simp only [Nat.cast_sum,apply_ite (fun n : ℕ => (n:ℝ)),Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat] at e
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro j _
  unfold line
  split_ifs <;> rfl

theorem inj : faithful touch := by
  intro f h
  rintro ⟨a,i⟩
  apply nonsingular (fun j => f (a,j)) _ i
  intro j
  simpa only [atRow,Bool.not_not] using h (!a,j)

end NutBlocks.Fano
end
end

section
noncomputable section
open NutInc
namespace NutBlocks.Fano

theorem units (a : F) (h : support a) :
    a ≠ 0 ∧ ∀ z, support (a*z) = support z := by
  revert a; decide +kernel

def transport (m : Equiv.Perm Bool) (f : Bool → Equiv.Perm F) : Equiv.Perm X where
  toFun x := (m x.1,f x.1 x.2)
  invFun y := (m.symm y.1,(f (m.symm y.1)).symm y.2)
  left_inv x := by simp
  right_inv x := by simp

theorem target (x y : X) (e : touch x y) :
    ∃ g : Equiv.Perm X, preserves touch g ∧ g (false,0) = x ∧ g (true,1) = y := by
  let m := Equiv.swap false x.1
  have h : m false = x.1 := Equiv.swap_apply_left _ _
  have k : m true = y.1 := by
    have ne := m.injective.ne (by decide : true ≠ false)
    rw [h] at ne
    have := e.1
    generalize x.1 = r, y.1 = s, m true = b at ne this ⊢
    cases r <;> cases s <;> cases b <;> first | rfl | contradiction
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let a := x.2+y.2
  obtain ⟨nz,act⟩ := units a e.2
  let t : Bool → F := fun v => if v then -x.2 else x.2
  let f := fun b => affine (t b) a nz
  refine ⟨transport m f,?_,Prod.ext h ?_,Prod.ext k ?_⟩
  · rintro ⟨r,i⟩ ⟨s,j⟩
    change (m r ≠ m s ∧ support ((a*i+t r)+(a*j+t s)) = true) ↔
      (r ≠ s ∧ support (i+j) = true)
    rw [m.injective.ne_iff]
    by_cases w : r=s
    · simp [w]
    have zero : t r + t s = 0 := by cases r <;> cases s <;> first | contradiction | simp [t]
    rw [add_add_add_comm,zero,add_zero,← mul_add,act]
  · change a*0+t false=x.2; simp [t]
  · change a*1+t true=y.2; simp [t,a]

theorem graph : Good touch 3 := by
  refine ⟨?_,by norm_num,?_,reg,inj⟩
  · intro x y e
    exact ⟨e.1.symm,by unfold line; rw [add_comm]; exact e.2⟩
  · intro i j k l x y
    obtain ⟨u,hu,a,b⟩ := target i j x
    obtain ⟨v,hv,c,d⟩ := target k l y
    refine ⟨u.symm.trans v,?_,?_,?_⟩
    · intro r s
      rw [Equiv.trans_apply,Equiv.trans_apply,hv _ _]
      simpa only [Equiv.apply_symm_apply] using (hu (u.symm r) (u.symm s)).symm
    · rw [Equiv.trans_apply,← a,u.symm_apply_apply,c]
    · rw [Equiv.trans_apply,← b,u.symm_apply_apply,d]

end NutBlocks.Fano
end
end
