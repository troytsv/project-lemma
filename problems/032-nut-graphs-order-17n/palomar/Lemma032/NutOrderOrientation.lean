module

public import Lemma032.NutOrderProducts
public import Lemma032.NutOrderCoordinates
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

@[expose] public section

section
/-! One side uses an unshifted graph. The other is a bipartite
graph in which a step has opposite signs at its two ends. -/
noncomputable section
open Finset NutInc
namespace NutBlocks.Directed

variable {p : ℕ} {A B : Type} {R : Rel A} {H : Rel (Bool × B)}

structure Steps (S : Finset (ZMod p)) : Prop where
  one : 1 ∈ S
  no : 0 ∉ S
  mult : ∀ x∈S, ∀ y∈S, x*y ∈ S

theorem available [Fact p.Prime] {k : ℕ} (dvd : k ∣ p-1) :
    ∃ S : Finset (ZMod p), Steps S ∧ S.card=k := by
  obtain ⟨g,og⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card] at og
  have dv : k ∣ orderOf g := og.symm ▸ dvd
  let a := g^(orderOf g/k)
  have ord : orderOf a = k := orderOf_pow_orderOf_div (orderOf_pos g).ne' dv
  let U := Subgroup.zpowers a
  let e : U ↪ ZMod p := ⟨fun x => x.val.val,fun _ _ m => Subtype.ext (Units.ext m)⟩
  refine ⟨univ.map e,⟨mem_map.mpr ⟨1,mem_univ _,rfl⟩,?_,?_⟩,?_⟩
  · intro hz
    obtain ⟨y,_,hy⟩ := mem_map.mp hz
    exact y.val.ne_zero hy
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨i*j,mem_univ _,rfl⟩
  rw [card_map,card_univ]
  exact Fintype.card_zpowers.trans ord

structure Striped (H : Rel (Bool × B)) : Prop where
  opp : ∀ ⦃x y⦄, H x y → x.1 ≠ y.1
  act : ∀ ⦃x y i j⦄, H x y → H i j →
    ∃ (g : Equiv.Perm (Bool × B)) (m : Equiv.Perm Bool), preserves H g ∧
      (∀ a, (g a).1=m a.1) ∧ g x=i ∧ g y=j

def sign (b : Bool) (a : ZMod p) := if b then -a else a

theorem opposite {b c : Bool} (h : b≠c) (z : ZMod p) : sign b (-z)=sign c z := by
  cases b <;> cases c <;> first | contradiction | simp [sign]

def along (S : Finset (ZMod p)) (H : Rel (Bool × B)) :
    Rel (ZMod p × (Bool × B)) :=
  fun x y => H x.2 y.2 ∧ sign x.2.1 (y.1-x.1) ∈ S

variable [Fintype A] [Fintype B] {r s : ℝ}

def board (S : Finset (ZMod p)) (F : Good R r) (z : ∀ a, ¬R a a)
    (J : Good H s) (σ : Striped H) : Board (ZMod p) A (Bool × B) where
  L := times Eq R
  R := along S H
  C := fun x y => x.1=y.1
  ls := fun h => ⟨h.1.symm,F.sym h.2⟩
  rs := fun {x y} h => ⟨J.sym h.1,by
    rw [← neg_sub,opposite (σ.opp h.1).symm]
    exact h.2⟩
  li := fun x h => z x.2 h.2
  ri := fun _ h => σ.opp h.1 rfl

end NutBlocks.Directed
end
end

section
noncomputable section
open NutInc
namespace NutBlocks.Directed

variable {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
variable {A B : Type} [Fintype A] [Fintype B] {R : Rel A} {H : Rel (Bool × B)} {r s : ℝ}

private theorem orient (m : Equiv.Perm Bool) (b : Bool) (k d : ZMod p) :
    sign (m b) (sign (m false) k * d) = k * sign b d := by
  have h := m.injective.ne (by decide : true≠false)
  cases b <;> generalize m true = t, m false = f at * <;> cases t <;> cases f <;>
    first | contradiction | simp [sign]

variable (T : Steps S) (F : Good R r) (z : ∀ a, ¬R a a) (J : Good H s) (σ : Striped H)
include T in
theorem placed {w : Equiv.Perm A} (a : preserves R w) {g : Equiv.Perm (Bool × B)}
    {m : Equiv.Perm Bool} (q : preserves H g) (c : ∀ y, (g y).1=m y.1)
    {k : ZMod p} (hk : k∈S) (base dest : ZMod p) :
    ∃ h : Equiv.Perm (ZMod p), h base=dest ∧ h (base+1)=dest+sign (m false) k ∧
      (board S F z J σ).Motion (h.prodCongr w,w) (h.prodCongr g,g) := by
  have pos : sign (m false) k ≠ 0 := by
    have e := ne_of_mem_of_not_mem hk T.no
    cases m false <;> simp [sign,e]
  let h := affine (dest-sign (m false) k*base) (sign (m false) k) pos
  refine ⟨h,by simp [h,affine],?_,fun _ => rfl,fun _ => rfl,
    fun x y => and_congr h.injective.eq_iff (a _ _),?_,fun _ _ => h.injective.eq_iff⟩
  · change sign (m false) k*(base+1)+(dest-sign (m false) k*base)=_
    ring
  intro x y
  refine and_congr (q _ _) ?_
  have eq : h y.1 - h x.1=sign (m false) k*(y.1-x.1) := by
    simp only [h,affine,Equiv.coe_fn_mk,add_sub_add_right_eq_sub,mul_sub]
  change sign (g x.2).1 (h y.1-h x.1) ∈ S ↔ sign x.2.1 (y.1-x.1) ∈ S
  rw [c,eq,orient]
  let d := sign x.2.1 (y.1-x.1)
  have u := torusAffine T.no T.mult 0 hk 0 d
  change k*d+0-(k*0+0)∈S ↔ d-0∈S at u
  simpa only [add_zero,mul_zero,sub_zero] using u

private theorem send {X : Type} {i j x : X} {u v : Equiv.Perm X} (a : u x=i) (b : v x=j) :
    (v*u⁻¹) i=j := by
  rw [←a,Equiv.Perm.mul_apply,show u⁻¹ (u x)=x from u.symm_apply_apply _,b]

include T in
theorem pattern [Nonempty A] [Nonempty B] : (board S F z J σ).Pattern := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨a',ha⟩ := F.neighbor a
  obtain ⟨b',hb⟩ := J.neighbor (false,b)
  let L := board S F z J σ
  have move (x y) (e : L.R x y) :
      ∃ f g, L.Motion f g ∧ g.1 (0,false,b)=x ∧ g.1 (1,b')=y := by
    obtain ⟨g,m,q,c,d,l⟩ := σ.act hb e.1
    obtain ⟨h,w,v,M⟩ := placed T F z J σ (w:=1) (fun _ _ => Iff.rfl) q c e.2 0 x.1
    refine ⟨_,_,M,Prod.ext w d,Prod.ext ?_ l⟩
    have i : m false=x.2.1 := (c (false,b)).symm.trans (congrArg Prod.fst d)
    rw [zero_add,i] at v
    change h 1=y.1
    rw [v]
    cases x.2.1 <;> simp [sign]
  refine ⟨⟨⟨(0,a),(0,a'),rfl,ha⟩,?_⟩,
    ⟨⟨(0,false,b),(1,b'),hb,by simpa [sign] using T.one⟩,?_⟩,
    fun x => ⟨(x.1,false,b),rfl⟩,fun y => ⟨(y.1,a),rfl⟩,?_⟩
  · intro x y i j e d
    obtain ⟨w,t,h,k⟩ := F.act e.2 d.2
    obtain ⟨u,a,_,M⟩ := placed T F z J σ t (g:=1) (m:=1) (fun _ _ => Iff.rfl)
      (fun _ => rfl) T.one x.1 i.1
    exact ⟨_,_,M,.inl ⟨Prod.ext a h,Prod.ext ((congrArg u e.1.symm).trans (a.trans d.1)) k⟩⟩
  · intro x y i j e d
    obtain ⟨_,_,m,v,w⟩ := move x y e
    obtain ⟨_,_,n,r,t⟩ := move i j d
    exact ⟨_,_,(n.mul m.inv).rev,.inl ⟨send v r,send w t⟩⟩
  · intro x y i j e d
    obtain ⟨w,h,k⟩ := F.trans x.2 i.2
    obtain ⟨_,v⟩ := J.neighbor y.2
    obtain ⟨_,u⟩ := J.neighbor j.2
    obtain ⟨g,m,q,c,l,_⟩ := σ.act v u
    obtain ⟨t,a,_,M⟩ := placed T F z J σ h q c T.one x.1 i.1
    change x.1=y.1 at e
    change i.1=j.1 at d
    exact ⟨_,_,M,Prod.ext a k,Prod.ext ((congrArg t e.symm).trans (a.trans d)) l⟩

end NutBlocks.Directed
end
end

section
namespace NutDensity
noncomputable section
open Finset Classical

variable {q r t b : ℕ} [NeZero q] [NeZero r]

def phase (i u : ZMod q) : ℂ := ZMod.stdAddChar (u*i)

theorem phase_order (i u : ZMod q) : phase i u ^ q = 1 := by
  rw [phase,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,
    AddChar.map_zero_eq_one]

theorem phase_add (i u v : ZMod q) : phase i (u+v) = phase i u * phase i v := by
  simp only [phase,add_mul,AddChar.map_add_eq_mul]

@[simp] theorem phase_zero (u : ZMod q) : phase 0 u = 1 := by simp [phase]

theorem phase_flat {u : ZMod q} (a : phase u 1 = 1) : u = 0 := by
  apply ZMod.injective_stdAddChar
  simpa only [phase,one_mul,AddChar.map_zero_eq_one] using a

end
end NutDensity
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

def plain (T : Finset (ZMod p)) (j : ZMod p) := ∑ u∈T, phase j u
theorem plain_sum (T : Finset (ZMod p)) (no : 0∉T) : ∑ j, plain T j = 0 := by
  unfold plain
  rw [sum_comm]
  exact sum_eq_zero (fun _ m => outside (ne_of_mem_of_not_mem m no))

end NutDensity.Lift
end
end

section
/-! Fourier transform of a one-dimensional directed shift sum.
The cyclotomic step is the specialization lemma for bands with n = 1. -/
noncomputable section
open Finset NutDensity NutDensity.Lift
namespace NutBlocks.Directed
variable {p : ℕ}

def D (S : Finset (ZMod p)) (f : ZMod p → ℝ) (i : ZMod p) :=
  ∑ s ∈ S, f (i+s)

def E (S : Finset (ZMod p)) (f : ZMod p → ℝ) (i : ZMod p) :=
  ∑ s ∈ S, f (i-s)

theorem commute (S : Finset (ZMod p)) (f : ZMod p → ℝ) (i : ZMod p) :
    E S (D S f) i = D S (E S f) i := by
  unfold D E
  rw [sum_comm]
  simp only [sub_add_eq_add_sub]

section Fourier
variable [NeZero p]

def ft (k : ZMod p) (f : ZMod p → ℝ) := ∑ x, phase k x * (f x : ℂ)

theorem ortho (x : ZMod p) : ∑ k, phase k x = if x=0 then (p:ℂ) else 0 := by
  by_cases h : x=0
  · simp [h,phase,ZMod.card]
  rw [ite_eq_right h]
  exact outside h

theorem invert (f : ZMod p → ℝ) (x : ZMod p) :
    (∑ k, phase k (-x)*ft k f) = (p:ℂ)*(f x : ℂ) := by
  unfold ft
  simp_rw [mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc,← phase_add,← sum_mul,ortho,neg_add_eq_zero]
  simp

theorem stationary (f : ZMod p → ℝ) (h : ∀ k ≠ 0, ft k f = 0) (x : ZMod p) :
    f x = f 0 := by
  have a (y : ZMod p) : (p:ℂ)*(f y : ℂ) = ft 0 f := by
    rw [← invert,sum_eq_single 0]
    · rw [phase_zero,one_mul]
    · intro k _ ne; rw [h k ne,mul_zero]
    · simp
  have nz : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  exact Complex.ofReal_injective (mul_left_cancel₀ nz ((a x).trans (a 0).symm))

theorem ft_add (k : ZMod p) (f g : ZMod p → ℝ) :
    ft k (fun i => f i + g i) = ft k f + ft k g := by
  simp only [ft,Complex.ofReal_add,mul_add,sum_add_distrib]

theorem ft_mul (k : ZMod p) (a : ℝ) (f : ZMod p → ℝ) :
    ft k (fun i => a*f i) = (a:ℂ)*ft k f := by
  simp only [ft,Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem ft_shift (k a : ZMod p) (f : ZMod p → ℝ) :
    ft k (fun i => f (i-a)) = phase k a * ft k f := by
  unfold ft
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight a)
  intro x
  rw [← mul_assoc,← phase_add]
  rw [Equiv.subRight_apply,add_sub_cancel]

def symbol (S : Finset (ZMod p)) (u : ZMod p → ZMod p) (k : ZMod p) :=
  ∑ s ∈ S, phase k (u s)

theorem ft_sum (S : Finset (ZMod p)) (u : ZMod p → ZMod p) (f : ZMod p → ℝ) (k : ZMod p) :
    ft k (fun i => ∑ s ∈ S, f (i-u s)) = symbol S u k * ft k f := by
  trans ∑ s ∈ S, ft k (fun i => f (i-u s))
  · unfold ft
    simp only [Complex.ofReal_sum,mul_sum]
    rw [sum_comm]
  simp only [ft_shift,← sum_mul,symbol]

theorem ft_D (S : Finset (ZMod p)) (f : ZMod p → ℝ) (k : ZMod p) :
    ft k (D S f) = symbol S Neg.neg k * ft k f := by
  unfold D
  simpa only [sub_neg_eq_add] using ft_sum S Neg.neg f k

theorem ft_E (S : Finset (ZMod p)) (f : ZMod p → ℝ) (k : ZMod p) :
    ft k (E S f) = symbol S id k * ft k f :=
  ft_sum S id f k

theorem band (S : Finset (ZMod p)) (u : ZMod p → ZMod p) :
    Band 1 (S.image u) (symbol S u) := by
  refine Band.sum (A:=S) (F:=fun s k => phase k (u s)) ?_
  intro s hs
  simpa only [one_mul] using
    (Band.atom (n:=1) (z:=(1:ℂ)) (by simp) (mem_image_of_mem u hs))

end Fourier

variable [Fact p.Prime] {S : Finset (ZMod p)}

theorem symbol_ne (pos : S.Nonempty) (no : 0 ∉ S) (u : ZMod p → ZMod p) (k : ZMod p) :
    symbol S u k ≠ 0 := by
  have lt : S.card < p := by
    exact lt_of_lt_of_eq (card_lt_card ⟨subset_univ _,fun h => no (h (mem_univ _))⟩)
      (card_univ.trans (ZMod.card p))
  intro h
  have z := (band S u).specialize (Nat.coprime_one_right _) (card_image_le.trans_lt lt) h
  have nz : (S.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr pos).ne'
  exact nz (by simpa [symbol] using z)

theorem ft_vanish {f : ZMod p → ℝ} (h : ∀ k, ft k f=0) (i : ZMod p) : f i=0 := by
  have z := invert f i
  simp only [h,mul_zero,sum_const_zero] at z
  have nz : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_left nz)

theorem D_zero {f : ZMod p → ℝ} (pos : S.Nonempty) (no : 0 ∉ S)
    (h : ∀ i, D S f i=0) : ∀ i, f i=0 := by
  apply ft_vanish
  intro k
  have z : ft k (D S f)=0 := by simp [ft,h]
  rw [ft_D] at z
  exact (mul_eq_zero.mp z).resolve_left (symbol_ne pos no _ _)

theorem E_zero {f : ZMod p → ℝ} (pos : S.Nonempty) (no : 0 ∉ S)
    (h : ∀ i, E S f i=0) : ∀ i, f i=0 := by
  apply ft_vanish
  intro k
  have z : ft k (E S f)=0 := by simp [ft,h]
  rw [ft_E] at z
  exact (mul_eq_zero.mp z).resolve_left (symbol_ne pos no _ _)

end NutBlocks.Directed
end
end

section
/-! The balanced mixed equation has only the constant solutions. -/
noncomputable section
open Finset NutDensity NutDensity.Lift
namespace NutBlocks.Directed
variable {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}

theorem recover (S : Finset (ZMod p)) (a : ZMod p) :
    ∑ k, phase k (-a)*symbol S id k = if a∈S then (p:ℂ) else 0 := by
  simp only [symbol,id_eq,mul_sum,← phase_add]
  rw [sum_comm]
  simp only [ortho,neg_add_eq_zero,sum_ite_eq]

theorem mass (S : Finset (ZMod p)) :
    (∑ k, symbol S Neg.neg k * symbol S id k) = (S.card:ℂ)*p := by
  trans ∑ s ∈ S, ∑ k, phase k (-s)*symbol S id k
  · simp only [symbol,sum_mul]
    rw [sum_comm]
  trans ∑ _s ∈ S, (p:ℂ)
  · exact sum_congr rfl (fun s hs => (recover S s).trans (ite_eq_left hs))
  rw [sum_const,nsmul_eq_mul]

theorem symbol_balance (pos : S.Nonempty) (no : 0 ∉ S) {k : ZMod p} (hk : k≠0) :
    2*(symbol S Neg.neg k * symbol S id k) -
      (S.card:ℂ)*(symbol S Neg.neg k + symbol S id k) ≠ 0 := by
  let u := symbol S Neg.neg
  let v := symbol S id
  let r := fun j => 2*(u j*v j) - (S.card:ℂ)*(u j+v j)
  have a : Band 1 univ u := (band S Neg.neg).widen (subset_univ _)
  have b : Band 1 univ v := (band S id).widen (subset_univ _)
  have c : Band 1 univ (fun j => u j*v j) := (a.mul b).widen (subset_univ _)
  have br : Band 1 univ r := by
    simpa only [Nat.cast_ofNat] using (c.smul 2).sub ((a.add b).smul S.card)
  intro h
  have all (j) : r j = 0 := by
    by_cases z : j=0
    · subst j
      simp [r,u,v,symbol]
      ring
    exact br.spread (Nat.coprime_one_right _) hk h j z
  have su : ∑ j, u j = 0 := by
    unfold u symbol
    rw [sum_comm]
    exact sum_eq_zero fun _ hs => outside (neg_ne_zero.mpr (ne_of_mem_of_not_mem hs no))
  have sv : ∑ j, v j = 0 := plain_sum S no
  have total : ∑ j, r j = 0 := sum_eq_zero (fun j _ => all j)
  have uv : (∑ j, u j*v j) = (S.card:ℂ)*p := mass S
  unfold r at total
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,su,sv,uv,
    add_zero,mul_zero,sub_zero] at total
  exact mul_ne_zero two_ne_zero (mul_ne_zero (by exact_mod_cast (card_pos.mpr pos).ne')
    (by exact_mod_cast NeZero.ne p)) total

theorem balanced {f : ZMod p → ℝ} (pos : S.Nonempty) (no : 0 ∉ S)
    (h : ∀ i, 2 * D S (E S f) i = (S.card : ℝ) * (D S f i + E S f i)) :
    ∀ i, f i = f 0 := by
  apply stationary
  intro k hk
  have w := congrArg (ft k) (show (fun i => 2 * D S (E S f) i) =
      (fun i => (S.card : ℝ) * (D S f i + E S f i)) from funext h)
  simp only [ft_mul,ft_add,ft_D,ft_E] at w
  push_cast at w
  apply mul_left_cancel₀ (symbol_balance pos no hk)
  rw [mul_zero]
  linear_combination w

end NutBlocks.Directed
end
end

section
/-! Eliminate the two parts of the bipartite label. -/
noncomputable section
open Finset
namespace NutBlocks.Directed

variable {p : ℕ} {S : Finset (ZMod p)} {f u v : ZMod p → ℝ} {r t m s : ℝ}

theorem scale_D (h : ∀ j, r*f j + s*u j=0) (S : Finset (ZMod p)) (i : ZMod p) :
    r*D S f i + s*D S u i=0 := by
  simp only [D,mul_sum,← sum_add_distrib]
  exact sum_eq_zero fun _ _ => h _

theorem scale_E (h : ∀ j, r*f j + s*u j=0) (S : Finset (ZMod p)) (i : ZMod p) :
    r*E S f i + s*E S u i=0 := by
  simp only [E,mul_sum,← sum_add_distrib]
  exact sum_eq_zero fun _ _ => h _

variable [Fact p.Prime]

theorem eliminate (pos : S.Nonempty) (no : 0∉S) (rp : 0<r) (sp : 0<s)
    (bal : r*s*S.card=2*t*m) (a : ∀ j, r*f j + t*(u j+v j)=0)
    (b : ∀ j, m*f j + s*D S v j=0) (c : ∀ j, m*f j + s*E S u j=0) :
    ∀ i, f i=f 0 := by
  apply balanced pos no
  intro i
  have h := scale_D (scale_E (u:=fun j => u j+v j) a S) S i
  have k := scale_E b S i
  have l := scale_D c S i
  have eq : D S (E S (fun j => u j+v j)) i=D S (E S u) i+D S (E S v) i := by
    simp only [D,E,sum_add_distrib]
  rw [eq] at h
  rw [commute] at k
  apply mul_left_cancel₀ (mul_pos rp sp).ne'
  linear_combination 2*s*h - 2*t*k - 2*t*l - (D S f i+E S f i)*bal

theorem d_inj (pos : S.Nonempty) (no : 0∉S)
    (h : ∀ i, D S f i = D S u i) (x) : f x=u x := by
  apply sub_eq_zero.mp
  apply D_zero (f:=fun y => f y-u y) pos no _ x
  intro i
  rw [D,sum_sub_distrib]
  exact sub_eq_zero.mpr (h i)

theorem e_inj (pos : S.Nonempty) (no : 0∉S)
    (h : ∀ i, E S f i = E S u i) (x) : f x=u x := by
  apply sub_eq_zero.mp
  apply E_zero (f:=fun y => f y-u y) pos no _ x
  intro i
  rw [E,sum_sub_distrib]
  exact sub_eq_zero.mpr (h i)

end NutBlocks.Directed
end
end

section
noncomputable section
open NutInc Finset Classical
namespace NutBlocks.Directed
variable {p : ℕ} {S : Finset (ZMod p)}
variable {A B : Type} [Fintype A] [Fintype B] {R : Rel A} {H : Rel (Bool × B)} {r s : ℝ}

def col (g : ZMod p × (Bool × B) → ℝ) (x : Bool × B) (i : ZMod p) := g (i,x)

def strip (S : Finset (ZMod p)) (g : ZMod p × (Bool × B) → ℝ) (i : ZMod p)
    (x : Bool × B) := if x.1 then D S (col g x) i else E S (col g x) i

private theorem column [NeZero p] (S : Finset (ZMod p)) (f : ZMod p → ℝ) (i : ZMod p)
    (b : Bool) :
    (∑ j, if sign b (j-i) ∈ S then f j else 0) = if b then E S f i else D S f i := by
  cases b
  · change (∑ j, if j-i∈S then f j else 0) = D S f i
    rw [← sum_filter]
    symm
    apply sum_bij (fun a _ => i+a)
    · intro a h; simpa using h
    · intro _ _ _ _ h; exact add_left_cancel h
    · intro j h; exact ⟨j-i,(mem_filter.mp h).2,add_sub_cancel ..⟩
    · intro _ _; rfl
  change (∑ j, if -(j-i)∈S then f j else 0) = E S f i
  rw [← sum_filter]
  symm
  apply sum_bij (fun a _ => i-a)
  · intro a h; simpa using h
  · intro _ _ _ _ h; exact sub_right_inj.mp h
  · intro j h; exact ⟨-(j-i),(mem_filter.mp h).2,by abel⟩
  · intro _ _; rfl

theorem block_row [NeZero p] (σ : Striped H) (g : ZMod p × (Bool × B) → ℝ)
    (i : ZMod p) (x : Bool × B) :
    row (along S H) g (i,x) = row H (strip S g i) x := by
  rw [row,Fintype.sum_prod_type,sum_comm,row]
  apply sum_congr rfl
  intro y _
  by_cases a : H x y
  · simp only [along,a,true_and,ite_true]
    refine (column S (col g y) i x.1).trans ?_
    have h := σ.opp a
    unfold strip
    generalize x.1=b, y.1=c at *
    cases b <;> cases c <;> first | rfl | contradiction
  simp only [along,a,false_and,ite_false,sum_const_zero]

variable [NeZero p] (S : Finset (ZMod p)) (F : Good R r) (z : ∀ a, ¬R a a)
    (J : Good H s) (σ : Striped H)

abbrev Y (p : ℕ) (B : Type) := ZMod p × (Bool × B)
abbrev Space (p : ℕ) (A B : Type) := V (ZMod p) A (Bool × B)

theorem left (v : Space p A B → ℝ) (i : ZMod p) (a : A) :
    row (board S F z J σ).graph.Adj v (.inl (i,a)) =
    row R (fun a' => v (.inl (i,a'))) a + ∑ b, v (.inr (i,b)) := by
  rw [row,Fintype.sum_sum_type]
  change row (times Eq R) (fun x => v (.inl x)) (i,a) +
    (∑ y : Y p B, if (board S F z J σ).C (i,a) y then v (.inr y) else 0) = _
  rw [prodRow,Fintype.sum_prod_type]
  rw [row]
  congr 1
  · rw [sum_eq_single i]
    · exact ite_eq_left rfl
    · exact fun _ _ h => ite_eq_right (Ne.symm h)
    · simp
  rw [sum_eq_single i]
  · simp [board]
  · intro j _ n; simp [board,Ne.symm n]
  · simp

theorem right (v : Space p A B → ℝ) (i : ZMod p) (b : Bool × B) :
    row (board S F z J σ).graph.Adj v (.inr (i,b)) =
    (∑ a, v (.inl (i,a))) + row H (strip S (fun x => v (.inr x)) i) b := by
  rw [row,Fintype.sum_sum_type]
  change (∑ x : ZMod p × A, if (board S F z J σ).C x (i,b) then v (.inl x) else 0) +
    row (along S H) (fun y => v (.inr y)) (i,b) = _
  rw [block_row σ,Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · simp [board]
  · intro j _ n; simp [board,n]
  · simp

end NutBlocks.Directed
end
end

section
/-! Solving the two full sets of row equations on the physical board. -/
noncomputable section
open NutInc Nut19 Finset
namespace NutBlocks.Directed

variable {p : ℕ} {S : Finset (ZMod p)}
variable {A B : Type} [Fintype A] [Fintype B] {R : Rel A} {H : Rel (Bool × B)} {r s : ℝ}

theorem collapse (F : Good R r) (f : A → ℝ) (a : ℝ)
    (h : ∀ x, row R f x + a=0) (x) : r*f x+a=0 := by
  have e (j) : row R f j = row R (fun _ => -a/r) j := by
    rw [constRow F.reg,mul_div_cancel₀ _ F.pos.ne']
    linarith [h j]
  rw [eqRow F.inj e x,mul_div_cancel₀ _ F.pos.ne',neg_add_cancel]

variable [Fact p.Prime] (T : Steps S) (F : Good R r) (z : ∀ a, ¬R a a)
    (J : Good H s) (σ : Striped H)

include T in
theorem solve (v : Space p A B → ℝ) (k : InAdjKernel (board S F z J σ).graph v)
    (a : A) (b : B) (w : ℝ)
    (bal₁ : 2*(Fintype.card B:ℝ)*w=r) (bal₂ : s*S.card*w=Fintype.card A) :
    ∃ c : ℝ, (∀ j x, v (.inl (j,x))=c) ∧ (∀ j y, v (.inr (j,y))=c*(-w)) := by
  let f := fun i => v (.inl (i,a))
  let g := fun y => v (.inr y)
  have pos : S.Nonempty := ⟨1,T.one⟩
  have Arow (i : ZMod p) (x) : r*v (.inl (i,x))+(∑ y, g (i,y))=0 := by
    apply collapse F (fun u => v (.inl (i,u))) _
    intro u
    exact (left S F z J σ v i u).symm.trans (k _)
  have xs (i : ZMod p) (x) : v (.inl (i,x))=f i :=
    mul_left_cancel₀ F.pos.ne' (add_right_cancel ((Arow i x).trans (Arow i a).symm))
  have Bstep (i : ZMod p) (y) :
      s*strip S g i y + Fintype.card A*f i=0 := by
    apply collapse J (strip S g i) _
    intro u
    have h := (right S F z J σ v i u).symm.trans (k _)
    simp only [xs,sum_const,card_univ,nsmul_eq_mul] at h
    rw [add_comm]
    exact h
  have Btop (x : B) (i) :
      Fintype.card A*f i+s*E S (col g (false,x)) i=0 := by
    rw [add_comm]; exact Bstep i (false,x)
  have Bbot (x : B) (i) :
      Fintype.card A*f i+s*D S (col g (true,x)) i=0 := by
    rw [add_comm]; exact Bstep i (true,x)
  have top (x : B) (i) : g (i,false,x)=g (i,false,b) :=
    e_inj (f:=col g (false,x)) (u:=col g (false,b)) pos T.no
      (fun j => mul_left_cancel₀ J.pos.ne' (add_left_cancel ((Btop x j).trans (Btop b j).symm))) i
  have bot (x : B) (i) : g (i,true,x)=g (i,true,b) :=
    d_inj (f:=col g (true,x)) (u:=col g (true,b)) pos T.no
      (fun j => mul_left_cancel₀ J.pos.ne' (add_left_cancel ((Bbot x j).trans (Bbot b j).symm))) i
  have e (j) : r*f j+Fintype.card B*(col g (false,b) j+col g (true,b) j)=0 := by
    have h := Arow j a
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at h
    have t : (∑ x, g (j,false,x))=Fintype.card B*g (j,false,b) :=
      (sum_congr rfl (fun x _ => top x j)).trans (by rw [sum_const,card_univ,nsmul_eq_mul])
    have u : (∑ x, g (j,true,x))=Fintype.card B*g (j,true,b) :=
      (sum_congr rfl (fun x _ => bot x j)).trans (by rw [sum_const,card_univ,nsmul_eq_mul])
    rw [t,u,add_comm (Fintype.card B * g (j,true,b)),← mul_add] at h
    exact h
  have bal : r*s*S.card=2*(Fintype.card B:ℝ)*Fintype.card A := by
    rw [←bal₁,←bal₂];ring
  have flat := eliminate pos T.no F.pos J.pos bal e (Bbot b) (Btop b)
  refine ⟨f 0,fun j x => (xs _ _).trans (flat _),?_⟩
  have back {i : ZMod p} {t : ℝ} (h : Fintype.card A*f i+s*t=0) :
      t=S.card*(f 0*(-w)) := by
    rw [flat] at h
    apply mul_left_cancel₀ J.pos.ne'
    linear_combination h + f 0*bal₂
  rintro j ⟨d,x⟩
  cases d
  · refine e_inj (f:=col g (false,x)) (u:=fun _ => f 0*(-w)) pos T.no ?_ j
    intro i
    simpa only [E,sum_const,nsmul_eq_mul] using back (Btop x i)
  refine d_inj (f:=col g (true,x)) (u:=fun _ => f 0*(-w)) pos T.no ?_ j
  intro i
  simpa only [D,sum_const,nsmul_eq_mul] using back (Bbot x i)

end NutBlocks.Directed
end
end

section
/-! The cap and the invariant cells refer to the very same graph. -/
noncomputable section
open NutInc Nut19 NutPrime NutBlocks Finset
namespace NutPrime

def marked (n d : ℕ) :=
  ∃ (I A B : Type) (_ : Fintype I) (_ : Fintype A) (_ : Fintype B),
    Fintype.card I=n ∧ 0<Fintype.card A ∧ 0<Fintype.card B ∧
      Fintype.card A+Fintype.card B=17 ∧
      ∃ D : Board I A B, D.Witness ∧ within D.graph d

theorem marked.cells {n d} (h : marked n d) : admits n := by
  obtain ⟨I,A,B,fI,fA,fB,i,a,b,s,D,m,_⟩ := h
  exact ⟨I,A,B,fI,fA,fB,i,a,b,s,D,m⟩

theorem marked.physical {n d} (h : marked n d) : boundedOrder (17*n) d := by
  obtain ⟨I,A,B,fI,fA,fB,i,_,_,s,D,⟨_,nut,vo,ed⟩,z⟩ := h
  refine ⟨NutBlocks.V I A B,inferInstance,?_,D.graph,nut,vo,ed,z⟩
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,←mul_add,s,i,mul_comm]

theorem marked.mono {n d e} (h : marked n d) (le : d≤e) : marked n e := by
  obtain ⟨I,A,B,fI,fA,fB,i,a,b,s,D,m,z⟩ := h
  exact ⟨I,A,B,fI,fA,fB,i,a,b,s,D,m,fun v => (z v).trans le⟩

end NutPrime
end

noncomputable section
open NutInc Nut19 NutPrime Finset
namespace NutBlocks.Directed

variable {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)} (T : Steps S)
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {R : Rel A} {H : Rel (Bool × B)} {r s : ℝ}
variable (F : Good R r) (z : ∀ a, ¬R a a) (J : Good H s) (σ : Striped H)

omit [Nonempty A] [Nonempty B] in
theorem constant (x y : ℝ) (u : Space p A B → ℝ)
    (a : ∀ i : ZMod p × A, u (.inl i)=x) (b : ∀ j : Y p B, u (.inr j)=y) :
    (∀ i : ZMod p × A, row (board S F z J σ).graph.Adj u (.inl i)=r*x+2*Fintype.card B*y) ∧
    (∀ j : Y p B, row (board S F z J σ).graph.Adj u (.inr j)=Fintype.card A*x+s*(S.card*y)) := by
  constructor
  · rintro ⟨i,k⟩
    rw [left]
    simp only [a,b,constRow F.reg,sum_const,card_univ,nsmul_eq_mul,
      Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  rintro ⟨i,k⟩
  rw [right]
  have d : strip S (fun l => u (.inr l)) i = fun _ => S.card*y := by
    funext t
    simp [strip,D,E,col,b]
  simp only [a,d,constRow J.reg,sum_const,card_univ,nsmul_eq_mul]

include T in
theorem nut (w : ℝ) (nz : w≠0)
    (bal₁ : 2*(Fintype.card B:ℝ)*w=r) (bal₂ : s*S.card*w=Fintype.card A) :
    IsNut (board S F z J σ).graph := by
  let v : Space p A B → ℝ := Sum.elim (fun _ => 1) (fun _ => -w)
  refine ⟨inferInstance,v,?_,fun u => ?_⟩
  · rintro (x|y) <;> simp [v,nz]
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    obtain ⟨c,l,q⟩ := solve T F z J σ u h a b w bal₁ bal₂
    refine ⟨c,?_⟩
    rintro (⟨i,a⟩|⟨i,b⟩)
    · simpa [v] using l i a
    exact q i b
  rintro ⟨c,h⟩
  obtain ⟨l,q⟩ := constant (S:=S) F z J σ c (c*(-w)) u
    (fun i => by simpa [v] using h (.inl i)) (fun j => h (.inr j))
  rintro (i|j)
  · refine Eq.trans (l i) ?_
    linear_combination -c*bal₁
  refine Eq.trans (q j) ?_
  linear_combination -c*bal₂

include T F z J σ in
theorem small {d : ℕ} (odd : Odd p) (w : ℝ) (nz : w≠0)
    (data : Fintype.card A + 2*Fintype.card B = 17 ∧
      2*(Fintype.card B:ℝ)*w=r ∧ s*S.card*w=Fintype.card A ∧
      r+2*Fintype.card B ≤ (d:ℝ) ∧ Fintype.card A+s*S.card ≤ (d:ℝ)) :
    marked p d := by
  obtain ⟨sum,a,b,x,y⟩ := data
  have size : Fintype.card (Space p A B)=17*p := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_bool,← mul_add,ZMod.card,sum,mul_comm]
  have o : Odd (Fintype.card (Space p A B)) := by rw [size];exact (by decide : Odd 17).mul odd
  refine ⟨ZMod p,A,Bool × B,inferInstance,inferInstance,inferInstance,ZMod.card _,
    Fintype.card_pos,Fintype.card_pos,?_,board S F z J σ,
    (pattern T F z J σ).witness o (nut T F z J σ w nz a b),fun u => ?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool]; exact sum
  have t : row (board S F z J σ).graph.Adj (fun _ => 1) u ≤ (d:ℝ) := by
    obtain ⟨l,h⟩ := constant (S:=S) F z J σ 1 1 (fun _ => 1) (fun _ => rfl) (fun _ => rfl)
    rcases u with i|j
    · rw [l,mul_one,mul_one]; exact x
    rw [h,mul_one,mul_one];exact y
  rw [row,count.cast,mul_one] at t
  exact_mod_cast t

end NutBlocks.Directed
end
end
