module

public import Lemma032.NutOrderPrimeCells
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

section
/-! Connectivity in the form needed for propagation and the maximum principle. -/
noncomputable section
open Nut19 NutBlocks Finset Classical
namespace NutPrime

variable {W : Type} {G : SimpleGraph W}
def Irred (G : SimpleGraph W) :=
  ∀ P : W → Prop, (∀ x y, G.Adj x y → P x → P y) → ∀ x y, P x → P y

variable [Fintype W]
def within (G : SimpleGraph W) (D : ℕ) := ∀ x, count (G.Adj x) ≤ D

theorem no_cut (nut : IsNut G) : Irred G := by
  obtain ⟨_,z,nz,span⟩ := nut
  have ker := (span z).mpr ⟨1,by simp⟩
  intro P close x y px
  by_contra ny
  let f := fun t => if P t then z t else 0
  have h : InAdjKernel G f := by
    intro v
    by_cases a : P v
    · apply Eq.trans _ (ker v)
      apply sum_congr rfl
      intro t _
      by_cases e : G.Adj v t
      · simp [e,f,close v t e a]
      simp [e]
    apply sum_eq_zero
    intro t _
    by_cases e : G.Adj v t
    · simp [e,f,show ¬P t from fun b => a (close t v e.symm b)]
    simp [e]
  obtain ⟨b,hb⟩ := (span f).mp h
  have zero : b=0 := (mul_eq_zero.mp (show b*z y=0 by rw [← hb];simp [f,ny])).resolve_right (nz y)
  exact nz x (by simpa [f,px,zero] using hb x)

def lap {A : Type} [AddCommGroup A] (G : SimpleGraph W) (f : W → A) (v : W) : A :=
  ∑ u, if G.Adj v u then f u-f v else 0

def Flat {A : Type} [AddCommGroup A] (G : SimpleGraph W) (f : W → A) :=
  ∀ v, lap G f v = 0

theorem lap_sum {A : Type} [AddCommGroup A] (f : W → A) (v : W) :
    lap G f v = ∑ u ∈ univ.filter (G.Adj v), (f u-f v) := by rw [sum_filter]; rfl

theorem minimum (c : Irred G) {f : W → ℤ} (h : Flat G f) (x y : W) : f x=f y := by
  obtain ⟨v,_,m⟩ := exists_min_image univ f (show (univ : Finset W).Nonempty from ⟨x,mem_univ x⟩)
  have all (z : W) : f z=f v := by
    apply c (fun z => f z=f v) _ v z rfl
    intro u w e eq
    have hut := h u
    rw [lap_sum] at hut
    have pos (t : W) (_ : t∈univ.filter (G.Adj u)) : 0 ≤ f t - f u := sub_nonneg.mpr
      (eq.symm ▸ m t (mem_univ _))
    exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg pos).mp hut w
      (mem_filter.mpr ⟨mem_univ _,e⟩))).trans eq
  exact (all x).trans (all y).symm

variable {A : Type} [CommRing A] {f g : W → A}

theorem lap_iso (σ : G ≃g G) (x : W) : lap G (fun u => f (σ u)) x = lap G f (σ x) := by
  exact Fintype.sum_equiv σ.toEquiv _ _ fun t => by
    simp only [show σ.toEquiv t = σ t from rfl,σ.map_rel_iff]

theorem Flat.iso (h : Flat G f) (σ : G ≃g G) : Flat G (fun v => f (σ v)) :=
  fun x => (lap_iso σ x).trans (h _)

theorem lap_sub (f g : W → A) (x : W) :
    lap G (fun u => f u-g u) x = lap G f x - lap G g x := by
  rw [lap_sum,lap_sum,lap_sum,← sum_sub_distrib]
  exact sum_congr rfl (fun u _ => sub_sub_sub_comm _ _ _ _)

theorem Flat.sub (h : Flat G f) (a : Flat G g) : Flat G (fun v => f v-g v) := by
  intro v
  rw [lap_sub,h _,a _,sub_zero]

theorem Flat.mul (h : Flat G f) (t : A) : Flat G (fun v => t*f v) := by
  intro v
  have z := h v
  rw [lap_sum] at z
  simp only [lap_sum,← mul_sub,← mul_sum,z,mul_zero]

end NutPrime
end
end

section
/-! Give a fixed-point-free automorphism of prime order product coordinates. -/
noncomputable section
open Classical Finset Function NutBlocks NutInc
namespace NutPrime
variable {W I : Type} {G : SimpleGraph W} {p : ℕ}

structure Rails (G : SimpleGraph W) (I : Type) (p : ℕ) where
  e : I × ZMod p ≃ W
  adj : ∀ i j z w a, G.Adj (e (i,z+a)) (e (j,w+a)) ↔ G.Adj (e (i,z)) (e (j,w))

namespace Rails

variable (T : Rails G I p)

def shift (a : ZMod p) : G ≃g G where
  toEquiv := T.e.symm.trans (((Equiv.refl I).prodCongr (Equiv.addRight a)).trans T.e)
  map_rel_iff' := by
    intro u v
    obtain ⟨⟨i,z⟩,rfl⟩ := T.e.surjective u
    obtain ⟨⟨j,w⟩,rfl⟩ := T.e.surjective v
    simpa using T.adj i j z w a

@[simp] theorem go (i : I) (z a : ZMod p) :
    T.shift a (T.e (i,z)) = T.e (i,z+a) := by
  change T.e ((Equiv.prodCongr (Equiv.refl I) (Equiv.addRight a)) (T.e.symm (T.e (i,z)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

include T in
theorem card [NeZero p] [Fintype I] [Fintype W] : Fintype.card I * p = Fintype.card W := by
  simpa only [Fintype.card_prod,ZMod.card] using Fintype.card_congr T.e

theorem zero (x) : T.shift 0 x = x := by
  obtain ⟨⟨i,z⟩,rfl⟩ := T.e.surjective x
  simp

theorem add (a b) (x) : T.shift a (T.shift b x) = T.shift (b+a) x := by
  obtain ⟨⟨i,z⟩,rfl⟩ := T.e.surjective x
  simp [add_assoc]

end Rails

variable {P : Equiv.Perm W}

def step (P : Equiv.Perm W) (z : ZMod p) (x : W) := P^[z.val] x

variable [Fact p.Prime]
theorem step_inj (hp : P^p=1) (x : W) (n : P x≠x) :
    Injective (fun z : ZMod p => step P z x) := by
  intro i j e
  have t := period_prime hp x n
  have a : i.val < minimalPeriod P x := t.symm ▸ i.val_lt
  have b : j.val < minimalPeriod P x := t.symm ▸ j.val_lt
  exact ZMod.val_injective p ((iterate_eq_iterate_iff_of_lt_minimalPeriod a b).mp e)

theorem step_sum (hp : P^p=1) (n : ∀ x, P x≠x) (a b : ZMod p) (x : W) :
    step P a (step P b x) = step P (a+b) x := by
  have e : (a+b).val = (a.val+b.val)%p := by
    rw [← ZMod.val_natCast,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  unfold step
  rw [← iterate_add_apply,e,show (a.val+b.val)%p=(a.val+b.val)%minimalPeriod P x by
    rw [period_prime hp x (n x)],iterate_mod_minimalPeriod_eq]

omit [Fact p.Prime] in
theorem step_adj (aut : preserves G.Adj P) (a : ZMod p) (x y) :
    G.Adj (step P a x) (step P a y) ↔ G.Adj x y := by
  unfold step
  induction a.val with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',iterate_succ_apply',aut]; exact ih

theorem coordinate_action [Fintype W] (aut : preserves G.Adj P) (hp : P^p=1) (n : ∀ x, P x≠x) :
    ∃ (I : Type) (_ : Fintype I), ∃ T : Rails G I p, ∀ a x, T.shift a x = step P a x := by
  let orb (x : W) := Set.range (fun z : ZMod p => step P z x)
  let I := Set.range orb
  let : Fintype I := Fintype.ofFinite I
  have one (x : W) : x∈orb x := ⟨0,by simp [step]⟩
  have equiv {x y} (a : y∈orb x) : orb y=orb x := by
    obtain ⟨z,rfl⟩ := a
    ext v
    constructor
    · rintro ⟨t,rfl⟩; exact ⟨_,(step_sum hp n t z x).symm⟩
    rintro ⟨t,rfl⟩
    exact ⟨t-z,by simp only [step_sum hp n,sub_add_cancel]⟩
  have choice (i : I) : ∃ x : W, orb x=i.val := i.property
  choose r h using choice
  let f := fun a : I × ZMod p => step P a.2 (r a.1)
  have iso (i : I) (t : ZMod p) : orb (f (i,t))=i.val :=
    (equiv (x:=r i) ⟨t,rfl⟩).trans (h i)
  have bij : Bijective f := by
    constructor
    · rintro ⟨i,t⟩ ⟨j,u⟩ e
      have ij : i=j := Subtype.ext ((iso i t).symm.trans ((congrArg orb e).trans (iso j u)))
      subst j
      exact Prod.ext rfl (step_inj hp (r i) (n _) e)
    intro v
    let i : I := ⟨orb v,v,rfl⟩
    have t : v∈orb (r i) := by rw [h]; exact one v
    obtain ⟨u,z⟩ := t
    exact ⟨(i,u),z⟩
  let T : Rails G I p :=
    { e := Equiv.ofBijective f bij, adj := by
        intro i j z w a
        change G.Adj (step P (z+a) (r i)) (step P (w+a) (r j)) ↔ _
        rw [add_comm z,add_comm w,← step_sum hp n,←step_sum hp n,step_adj aut]
        rfl }
  refine ⟨I,inferInstance,T,?_⟩
  intro a x
  obtain ⟨⟨i,z⟩,rfl⟩ := T.e.surjective x
  rw [T.go]
  exact (show step P (z+a) (r i)=step P a (step P z (r i)) by rw [add_comm,step_sum hp n])

theorem coordinate [Fintype W] (aut : preserves G.Adj P) (hp : P^p=1) (n : ∀ x, P x≠x) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Rails G I p) := by
  obtain ⟨I,f,T,_⟩ := coordinate_action aut hp n
  exact ⟨I,f,⟨T⟩⟩

end NutPrime
end
end

section
/-! A simultaneous short lift over a prime field. -/
noncomputable section
open Classical Finset
namespace NutPrime

variable {p b : ℕ} [Fact p.Prime]

theorem short_lift (S : Finset (ZMod p)) (pos : 0<b) (big : b^S.card < p) :
    ∃ a : ZMod p, a ≠ 0 ∧ ∀ x∈S, ∃ n : ℤ, (n : ZMod p) = a*x ∧ |n| * b ≤ p := by
  have pp := (Fact.out : p.Prime).pos
  let box (z : ZMod p) (x : S) : Fin b :=
    ⟨b*(z*x.val).val/p, by
      exact
        (Nat.div_lt_iff_lt_mul pp).mpr (Nat.mul_lt_mul_of_pos_left (z*x.val).val_lt pos)⟩
  obtain ⟨i,j,n,e⟩ := Fintype.exists_ne_map_eq_of_card_lt box
    (by simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,ZMod.card] using big)
  refine ⟨i-j,sub_ne_zero.mpr n,fun x hx => ?_⟩
  have eq : b*(i*x).val/p = b*(j*x).val/p := by
    exact congrArg Fin.val (congrFun e ⟨x,hx⟩)
  refine ⟨(↑(i*x).val:ℤ) - (j*x).val,by simp [sub_mul],?_⟩
  have t (u v : ℕ) (h : b*u/p=b*v/p) : (↑u-(v:ℤ))*b ≤ (p:ℤ) := by
    have a : b*u < b*v+p := by
      have c := Nat.lt_div_mul_add (a:=b*u) pp
      rw [h] at c
      exact c.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self _ _) p)
    have z : (b:ℤ)*u < (b:ℤ)*v+p := by exact_mod_cast a
    linarith
  rw [← abs_of_nonneg (Int.natCast_nonneg b),←abs_mul,abs_le]
  exact ⟨by linarith [t _ _ eq.symm],t _ _ eq⟩

end NutPrime
end
end

section
/-! Short representatives turn a modular harmonic equation into an integer one. -/
noncomputable section
open Classical NutBlocks Finset
namespace NutPrime

variable {W : Type} [Fintype W] {G : SimpleGraph W} {p b k D : ℕ} [Fact p.Prime]

theorem bounds (c : Irred G) (maxD : within G D) (margin : 2*k*D < b)
    {f : W → ZMod p} (h : Flat G f)
    (small : ∀ x, ∃ n : ℤ, (n:ZMod p)=f x ∧ |n| * b ≤ (k:ℤ)*p)
    (x y : W) : f x=f y := by
  choose n lift t using small
  have positive : (0:ℤ) < b := by exact_mod_cast (by omega : 0<b)
  have pp := (Fact.out : p.Prime).pos
  have l : Flat G n := by
    intro i
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=(p:ℤ))
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa only [lap_sum,Int.cast_sum,Int.cast_sub,lift] using h i
    let S := univ.filter (G.Adj i)
    have q : S.card ≤ D := maxD i
    have a (j) : |n j-n i| * b ≤ (2:ℤ)*k*p := by
      have e := mul_le_mul_of_nonneg_right (abs_sub (n j) (n i)) positive.le
      linarith [t j,t i]
    have m : |lap G n i| * (b:ℤ) < (p:ℤ)*b := by
      rw [lap_sum]
      calc
        _ ≤ (∑ j∈S, |n j-n i|) * b := mul_le_mul_of_nonneg_right
          (abs_sum_le_sum_abs _ _) positive.le
        _ = ∑ j∈S, |n j-n i| * b := sum_mul ..
        _ ≤ ∑ _∈S, 2*(k:ℤ)*p := sum_le_sum fun j _ => a j
        _ = (S.card:ℤ)*(2*k*p) := by rw [sum_const,nsmul_eq_mul]
        _ < (p:ℤ)*b := by
          have u := Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_left (2*k) q).trans_lt margin) pp
          rw [mul_comm (p:ℤ) _,←mul_assoc,mul_comm (↑S.card:ℤ)]
          exact_mod_cast u
    have z := lt_of_mul_lt_mul_right m positive.le
    rw [Int.natAbs_natCast]
    rw [← Int.natCast_natAbs] at z
    exact_mod_cast z
  rw [←lift x,←lift y,minimum c l x y]

theorem few_values (c : Irred G) (maxD : within G D) (margin : 2*D<b)
    {f : W → ZMod p} (h : Flat G f) (small : b^(univ.image f).card<p)
    (x y : W) : f x=f y := by
  obtain ⟨u,nz,a⟩ := short_lift (univ.image f) (by omega : 0<b) small
  apply mul_left_cancel₀ nz
  apply bounds c maxD (k:=1) (b:=b) (by omega) (h.mul u) _ x y
  intro i
  simpa only [Nat.cast_one,one_mul] using a (f i) (mem_image_of_mem _ (mem_univ i))

end NutPrime
end
end

section
/-! Find a nonconstant modular harmonic function with constant increments
on the orbits of an automorphism. -/
noncomputable section
open Finset Classical Function
namespace NutPrime.Rails
variable {W I : Type} {G : SimpleGraph W} {p : ℕ}
variable (T : Rails G I p)

def linearAlong (f : W → ZMod p) (v : ZMod p) := ∀ x a, f (T.shift a x) = f x+a*v

variable {T} {f : W → ZMod p} {v : ZMod p}

theorem linearAlong.at_level (h : T.linearAlong f v) (i z) :
    f (T.e (i,z)) = f (T.e (i,0)) + z*v := by simpa using h (T.e (i,0)) z

variable [Fintype W] [Fintype I] [Fact p.Prime]

omit [Fintype I] in
theorem linearAlong.lap_eq (h : T.linearAlong f v) (x a) :
    lap G f (T.shift a x) = lap G f x := by
  rw [←lap_iso]
  simp only [lap,h _ _,add_sub_add_right_eq_sub]

omit [Fintype W] [Fintype I] in
theorem linearAlong.per_pair (h : T.linearAlong f v) (i j : I) :
    (∑ z, if G.Adj (T.e (i,0)) (T.e (j,z)) then f (T.e (j,z))-f (T.e (i,0)) else 0) =
    -(∑ z, if G.Adj (T.e (j,0)) (T.e (i,z)) then f (T.e (i,z))-f (T.e (j,0)) else 0) := by
  rw [←sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.neg (ZMod p))
  intro z
  have e : G.Adj (T.e (j,0)) (T.e (i,-z)) ↔ G.Adj (T.e (i,0)) (T.e (j,z)) := by
    simpa [G.adj_comm (T.e (j,z))] using T.adj j i z 0 (-z)
  simp only [Equiv.neg_apply,e]
  split
  · rw [h.at_level j z,h.at_level i (-z),neg_mul]; ring
  simp

theorem linearAlong.balanced (h : T.linearAlong f v) :
    (∑ i, lap G f (T.e (i,0))) = -(∑ i, lap G f (T.e (i,0))) := by
  let R (i j : I) := ∑ z, if G.Adj (T.e (i,0)) (T.e (j,z)) then
    f (T.e (j,z))-f (T.e (i,0)) else 0
  have r (i) : lap G f (T.e (i,0)) = ∑ j, R i j := by
    unfold lap
    rw [←Equiv.sum_comp T.e,Fintype.sum_prod_type]
  simp_rw [r]
  conv => rhs; rw [sum_comm]
  simp only [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h.per_pair i j

variable (T)
def tilt (o : I) (b : I → ZMod p) (x : W) :=
  b (T.e.symm x).1 + (T.e.symm x).2 * b o

omit [Fintype W] [Fintype I] in
theorem tilt_step (o : I) (b : I → ZMod p) : T.linearAlong (T.tilt o b) (b o) := by
  intro x z
  obtain ⟨⟨i,w⟩,rfl⟩ := T.e.surjective x
  simp [tilt,add_mul,add_assoc]

include T in
theorem nonconstant (o : I) (odd : (2:ZMod p) ≠ 0) :
    ∃ f v, T.linearAlong f v ∧ Flat G f ∧ ¬(∀ x y, f x=f y) := by
  let L := fun (b : I → ZMod p) (i : I) => lap G (T.tilt o b) (T.e (i,0))
  have fail : ¬Injective L := by
    intro inj
    obtain ⟨b,h⟩ := Finite.surjective_of_injective inj (fun i => if i=o then 1 else 0)
    have z : ∑ i, L b i = -(∑ i, L b i) := (T.tilt_step o b).balanced
    simp only [h,sum_ite_eq',mem_univ,ite_true] at z
    exact odd (by rw [show (2:ZMod p)=1+1 by ring]; exact add_eq_zero_iff_eq_neg.mpr z)
  simp only [Injective,not_forall] at fail
  obtain ⟨a,b,eq,ne⟩ := fail
  let f x := T.tilt o a x - T.tilt o b x
  have along : T.linearAlong f (a o-b o) := by
    intro x t
    simp only [f,T.tilt_step o a x t,T.tilt_step o b x t,mul_sub,add_sub_add_comm]
  refine ⟨f,_,along,?_,?_⟩
  · intro x
    obtain ⟨⟨i,z⟩,rfl⟩ := T.e.surjective x
    have h := along.lap_eq (T.e (i,0)) z
    simp only [go,zero_add] at h
    rw [h,lap_sub]
    exact sub_eq_zero.mpr (congrFun eq i)
  intro constant
  have z := constant (T.e (o,1)) (T.e (o,0))
  rw [along.at_level o 1,one_mul,add_eq_left] at z
  apply ne
  funext i
  have g := constant (T.e (i,0)) (T.e (o,0))
  apply sub_eq_zero.mp
  simpa [f,tilt,sub_eq_zero.mp z] using g

end NutPrime.Rails
end
end

section
noncomputable section
open Finset Function Classical
namespace NutPrime
variable {W I : Type} {G : SimpleGraph W} {p b D : ℕ} [Fact p.Prime]

namespace Rails
variable [Fintype W] [Fintype I] {T : Rails G I p} {f : W → ZMod p}

theorem same_rail (c : Irred G) (maxD : within G D) (margin : 2*D<b)
    (big : b^Fintype.card I < p) (h : Flat G f) (v : T.linearAlong f 0) (x y) :
    f x=f y := by
  apply few_values c maxD margin h _ x y
  apply lt_of_le_of_lt _ big
  apply Nat.pow_le_pow_right (by omega)
  have sub : univ.image f ⊆ univ.image (fun i => f (T.e (i,0))) := by
    intro z e
    obtain ⟨t,_,rfl⟩ := mem_image.mp e
    obtain ⟨⟨i,j⟩,rfl⟩ := T.e.surjective t
    exact mem_image.mpr ⟨i,mem_univ _,by simp [v.at_level i j]⟩
  exact ((card_le_card sub).trans card_image_le).trans_eq card_univ

theorem chart (o : I) (c : Irred G) (maxD : within G D) (margin : 2*D<b)
    (big : b^Fintype.card I < p) (odd : (2:ZMod p)≠0) (T : Rails G I p) :
    ∃ f, Flat G f ∧ T.linearAlong f 1 := by
  obtain ⟨g,v,a,h,n⟩ := nonconstant T o odd
  have nv : v≠0 := by
    rintro rfl
    exact n (same_rail c maxD margin big h a)
  refine ⟨_,h.mul v⁻¹,fun x z => ?_⟩
  rw [a x z,mul_add,mul_one,mul_comm z v,←mul_assoc,inv_mul_cancel₀ nv,one_mul]

end Rails
end NutPrime
end
end

section
/-! Small-degree affine quotient theorem. -/
noncomputable section
open Finset Function Classical
namespace NutPrime
variable {W I : Type} {G : SimpleGraph W} {p D : ℕ}

def Affine (G : SimpleGraph W) (f : W → ZMod p) :=
  ∀ g : G ≃g G, ∃ u b : ZMod p, u≠0 ∧ ∀ x, f (g x)=u*f x+b

namespace Rails
variable [Fact p.Prime] {T : Rails G I p} {f : W → ZMod p}

theorem fixed_step {a : ZMod p} (n : a ≠ 0) (h : ∀ x, f (T.shift a x) = f x) :
    T.linearAlong f 0 := by
  intro x t
  rw [mul_zero,add_zero]
  have q (k : ℕ) : f (T.shift (k*a) x) = f x := by
    induction k with
    | zero => rw [Nat.cast_zero,zero_mul,T.zero]
    | succ k e =>
      rw [Nat.cast_succ,add_mul,one_mul,←T.add,h,e]
  simpa only [ZMod.natCast_zmod_val,div_mul_cancel₀ _ n] using q (t/a).val

end Rails
end NutPrime
end
end

section
noncomputable section
open NutInc Nut19 NutBlocks Finset Classical
namespace NutDensity
def regularDegree {W : Type} [Fintype W] (G : SimpleGraph W) (d : ℕ) : Prop :=
  ∀ v, count (G.Adj v) = d

end NutDensity
end
end

section
noncomputable section
open NutBlocks NutInc Nut19
namespace NutDensity
def regularOrder (N d : ℕ) :=
  ∃ (W : Type) (_ : Fintype W), Fintype.card W = N ∧
    ∃ G : SimpleGraph W, IsNut G ∧ HasVertexOrbits G 2 ∧ HasEdgeOrbits G 3 ∧ regularDegree G d

end NutDensity
end
end

section
/-! On a regular nut graph of odd order with two vertex orbits, the
number of neighbours in each orbit is independent of the vertex. -/
noncomputable section
open Nut19 NutBlocks Classical Finset
open scoped Sym2
namespace NutDensity
variable {W : Type} [Fintype W] {G : SimpleGraph W} {d : ℕ}

structure Colours (G : SimpleGraph W) where
  c : W → Fin 2
  onto : Function.Surjective c
  orbit : ∀ x y, c x=c y ↔ ∃ f : G ≃g G, f x=y

namespace Colours

variable (D : Colours G)

abbrev Part (i : Fin 2) := {v : W // D.c v=i}

omit [Fintype W] in
theorem keep (g : G ≃g G) (v : W) : D.c (g v) = D.c v :=
  ((D.orbit v (g v)).mpr ⟨g,rfl⟩).symm

omit [Fintype W] in
theorem move {i : Fin 2} (a b : D.Part i) : ∃ g : G ≃g G, g a.val=b.val :=
  (D.orbit ..).mp (a.property.trans b.property.symm)

omit [Fintype W] in
theorem full (i : Fin 2) : Nonempty (D.Part i) := by
  obtain ⟨v,h⟩ := D.onto i
  exact ⟨v,h⟩

def perm (i : Fin 2) (g : G ≃g G) : Equiv.Perm (D.Part i) where
  toFun v := ⟨g v.val,(D.keep ..).trans v.property⟩
  invFun v := ⟨g.symm v.val,(D.keep ..).trans v.property⟩
  left_inv _ :=  Subtype.ext (g.symm_apply_apply _)
  right_inv _ :=  Subtype.ext (g.apply_symm_apply _)

omit [Fintype W] in
theorem cases (v : W) (i j : Fin 2) (ne : i≠j) : D.c v=i ∨ D.c v=j := by omega

def both (i j : Fin 2) (ne : i≠j) : D.Part i ⊕ D.Part j ≃ W :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    constructor
    · rintro (a|a) (b|b) e
      · exact congrArg Sum.inl (Subtype.ext e)
      · exact (ne (a.property.symm.trans ((congrArg D.c e).trans b.property))).elim
      · exact (ne (b.property.symm.trans ((congrArg D.c e.symm).trans a.property))).elim
      · exact congrArg Sum.inr (Subtype.ext e)
    · intro v
      rcases D.cases v i j ne with h|h
      · exact ⟨.inl ⟨v,h⟩,rfl⟩
      · exact ⟨.inr ⟨v,h⟩,rfl⟩)

theorem card (i j : Fin 2) (ne : i≠j) :
    Fintype.card (D.Part i) + Fintype.card (D.Part j) = Fintype.card W :=
  (Fintype.card_sum ..).symm.trans (Fintype.card_congr (D.both i j ne))

theorem split {Y : Type} [AddCommMonoid Y] (i j : Fin 2) (ne : i≠j) (f : W → Y) :
    ∑ v, f v = (∑ v : D.Part i, f v.val) + (∑ v : D.Part j, f v.val) := by
  rw [← Equiv.sum_comp (D.both i j ne),Fintype.sum_sum_type]
  rfl

def into (i : Fin 2) (v : W) := count (fun z : D.Part i => G.Adj v z.val)

theorem valence (r : regularDegree G d) (v : W) :
    D.into 0 v+D.into 1 v=d := by
  rw [← r v,into,into,count.sum,count.sum,count.sum,D.split 0 1 (by decide)]

theorem total (r : regularDegree G d) (i : Fin 2) :
    ∑ v, D.into i v = Fintype.card (D.Part i)*d := by
  unfold into
  rw [count.transpose (fun v (w : D.Part i) => G.Adj v w.val)]
  have e (w : D.Part i) : count (fun v => G.Adj v w.val) = d :=
    (count.relabel (P:=fun v => G.Adj v w.val) (Q:=G.Adj w.val)
      (Equiv.refl W) (fun v => G.adj_comm _ _)).trans (r _)
  simp only [e,sum_const,card_univ,smul_eq_mul]

theorem common (o : Odd (Fintype.card W)) (nut : IsNut G)
    (r : regularDegree G d) (pos : 0<d) (v w : W) : D.into 0 v=D.into 0 w := by
  obtain ⟨_,z,nz,span⟩ := nut
  obtain ⟨a⟩ := D.full 0
  obtain ⟨b⟩ := D.full 1
  have same {i : Fin 2} (x y : D.Part i) : z x.val = z y.val := by
    obtain ⟨g,h⟩ := D.move x y
    exact (fixed_profile o nz span g x.val).symm.trans (congrArg z h)
  have rel (x) : (D.into 0 x : ℝ)*z a.val + (D.into 1 x : ℝ)*z b.val = 0 := by
    have h := (span z).mpr ⟨1,by simp⟩ x
    rw [D.split 0 1 (by decide)] at h
    simpa only [fun u => same u a,fun u => same u b,count.cast,into] using h
  have eq (x) : (D.into 0 x:ℝ)*(z a.val-z b.val) = -(d:ℝ)*z b.val := by
    have h : (D.into 0 x:ℝ)+D.into 1 x=d := by exact_mod_cast D.valence r x
    linear_combination rel x - z b.val * h
  have h := eq v
  have u : z a.val-z b.val ≠ 0 := by
    intro e
    rw [e,mul_zero] at h
    exact (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast pos.ne' : (d:ℝ) ≠ 0)) (nz _)) h.symm
  exact_mod_cast mul_right_cancel₀ u (h.trans (eq w).symm)

end Colours
end NutDensity
end
end

section
noncomputable section
open Nut19 NutBlocks Classical Finset
open scoped Sym2
namespace NutDensity
variable {W : Type} [Fintype W] {G : SimpleGraph W} {d : ℕ}

theorem degree_even (o : Odd (Fintype.card W)) (r : regularDegree G d) : Even d := by
  have h (v : W) : G.degree v = d := by
    rw [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]
    exact r v
  have e := G.sum_degrees_eq_twice_card_edges
  simp only [h,sum_const,card_univ,smul_eq_mul] at e
  exact (Nat.even_mul.mp (even_iff_two_dvd.mpr ⟨_,e⟩)).resolve_left (Nat.not_even_iff_odd.mpr o)

theorem degree_pos (r : regularDegree G d) (ed : HasEdgeOrbits G 3) : 0 < d := by
  obtain ⟨_,onto,_⟩ := ed
  obtain ⟨⟨e,h⟩,_⟩ := onto 0
  clear * - r e h
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [← r x]
    exact count.pos (P:=G.Adj x) (x:=y) h

namespace Colours
variable (D : Colours G)

theorem part_count (o : Odd (Fintype.card W)) (r : regularDegree G d) (pos : 0<d)
    {i : Fin 2} {k : ℕ} (eq : ∀ x, D.into i x=k) :
    0<k ∧ Even k ∧ Fintype.card W*k = Fintype.card (D.Part i)*d := by
  have t := D.total r i
  simp only [eq,sum_const,card_univ,smul_eq_mul] at t
  have e : Even (Fintype.card W*k) := t.symm ▸ (degree_even o r).mul_left _
  have := D.full i
  have p : 0<Fintype.card W*k := t.symm ▸ (Nat.mul_pos Fintype.card_pos pos)
  exact ⟨Nat.pos_of_mul_pos_left p,(Nat.even_mul.mp e).resolve_left (Nat.not_even_iff_odd.mpr o),t⟩

end Colours
end NutDensity
end
end

section
noncomputable section
open Nut19 NutBlocks Classical Finset
open scoped Sym2
namespace NutDensity.Colours
variable {W : Type} [Fintype W] {G : SimpleGraph W}
variable {D : Colours G} {i j : Fin 2}

theorem neighbour (v : W) (pos : 0 < D.into i v) :
    ∃ x : D.Part i, G.Adj v x.val := by
  obtain ⟨x,h⟩ := card_pos.mp pos
  exact ⟨x,(mem_filter.mp h).2⟩

theorem pair_distinct (nut : IsNut G) {x y z : W}
    (xy : x≠y) (zx : z≠x) (zy : z≠y) (rows : ∀ u, G.Adj x u ↔ G.Adj y u) : False := by
  obtain ⟨_,w,nz,span⟩ := nut
  let ind := fun (a u : W) => if u=a then (1:ℝ) else 0
  have total (v a) : (∑ u, if G.Adj v u then ind a u else 0) = if G.Adj v a then 1 else 0 := by
    rw [sum_eq_single a]
    · simp [ind]
    · intro b _ ne; simp [ind,ne]
    · simp
  have h : InAdjKernel G (fun u => ind x u - ind y u) := by
    intro v
    have comp (u) : (if G.Adj v u then ind x u-ind y u else 0)
        = (if G.Adj v u then ind x u else 0) - (if G.Adj v u then ind y u else 0) := by
      split <;> simp
    simp only [comp,sum_sub_distrib,total]
    simp only [G.adj_comm v,rows,sub_self]
  obtain ⟨c,e⟩ := (span _).mp h
  have a : c=0 := (mul_eq_zero.mp (show c*w z=0 from by rw [← e]; simp [ind,zx,zy])).resolve_right (nz z)
  have b := e x
  simp [a,ind,xy] at b

end NutDensity.Colours
end
end

section
/-! Cauchy's theorem and a local propagation argument. -/
noncomputable section
open NutInc NutBlocks NutDensity Nut19 Function Finset Classical
namespace NutPrime

variable {W : Type} {G : SimpleGraph W} {D p s : ℕ}
abbrev GroupOf (G : SimpleGraph W) := autos G.Adj

def iso (g : GroupOf G) : G ≃g G where
  toEquiv := g.val
  map_rel_iff' := g.property _ _

def act (C : Colours G) (i : Fin 2) : GroupOf G →* Equiv.Perm (C.Part i) where
  toFun g := C.perm i (iso g)
  map_one' := rfl
  map_mul' _ _ := rfl

variable [Fintype W]

theorem part_divides (C : Colours G) (i : Fin 2) :
    Fintype.card (C.Part i) ∣ Fintype.card (GroupOf G) := by
  have := C.full i
  apply action_dvd (act C i)
  intro u v
  obtain ⟨g,e⟩ := C.move u v
  exact ⟨⟨g.toEquiv,fun _ _ => g.map_rel_iff⟩,Subtype.ext e⟩

variable [Fact p.Prime]

theorem free_action (c : Irred G) (maxD : within G D) (dp : D<p)
    (P : Equiv.Perm W) (aut : preserves G.Adj P) (hp : P^p=1) (n : P≠1) :
    ∀ x, P x≠x := by
  intro x fixed
  apply n
  ext y
  apply c (fun z => P z=z) _ x y fixed
  intro u v e h
  by_contra ne
  let S := univ.filter (G.Adj u)
  have closed (a : ZMod p) : step P a v∈S := by
    have t : step P a u = u := iterate_fixed h _
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [t] using (step_adj aut a _ _).mpr e⟩
  have l := Fintype.card_le_of_injective (fun a : ZMod p => (⟨step P a v,closed a⟩ : S))
    (fun _ _ z => step_inj hp v ne (congrArg Subtype.val z))
  rw [ZMod.card,Fintype.card_coe] at l
  exact dp.not_ge (l.trans (maxD u))

theorem rails (c : Irred G) (maxD : within G D) (dp : D<p)
    (C : Colours G) (dv : p∣Fintype.card (C.Part 0)) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Rails G I p) := by
  obtain ⟨g,h⟩ := exists_prime_orderOf_dvd_card p (dv.trans (part_divides C 0))
  have hp : g.val^p=1 := by rw [← Subgroup.coe_pow,←h,pow_orderOf_eq_one];rfl
  have ne : g.val ≠ 1 := by
    intro q
    have a : g=1 := Subtype.ext q
    rw [a,orderOf_one] at h
    have := (Fact.out : p.Prime).one_lt
    omega
  exact coordinate g.property hp (free_action c maxD dp g.val g.property hp ne)

end NutPrime
end
end

section
/-! The three unordered edge types on an odd-order nut with two vertex orbits. -/
noncomputable section
open Classical Finset Function Nut19 NutBlocks NutDensity
open scoped Sym2
namespace NutPrime

variable {W : Type} [Fintype W] {G : SimpleGraph W} (C : Colours G)

theorem neighbours (o : Odd (Fintype.card W)) (nut : IsNut G)
    (x : W) (i : Fin 2) : 0 < C.into i x := by
  have ex : ∃ y, G.Adj x y := by
    obtain ⟨v,e⟩ := C.onto (1-C.c x)
    have ne : v≠x := by
      intro h
      rw [h] at e
      generalize C.c x = c at e
      revert e
      fin_cases c <;> decide
    by_contra! h
    exact ne (no_cut nut (· = x) (by rintro u y a rfl; exact (h y a).elim) x v rfl)
  obtain ⟨y,e⟩ := ex
  let j := (1-i : Fin 2)
  have ij : i≠j := by unfold j;fin_cases i <;> decide
  rcases C.cases y i j ij with h|h
  · exact count.pos (P:=fun z : C.Part i => G.Adj x z.val) (x:=⟨y,h⟩) e
  obtain ⟨_,z,nz,span⟩ := nut
  have eq (u : C.Part j) : z u.val=z y := by
    obtain ⟨g,rfl⟩ := (C.orbit u.val y).mp (u.property.trans h.symm)
    exact (fixed_profile o nz span g _).symm
  have t := (span z).mpr ⟨1,by simp⟩ x
  rw [C.split i j ij] at t
  have pos : 0<C.into j x := count.pos (P:=fun v : C.Part j => G.Adj x v.val) (x:=⟨y,h⟩) e
  by_contra n
  have a : (∑ v : C.Part i, if G.Adj x v.val then z v.val else 0)=0 :=
    sum_eq_zero fun v _ => ite_eq_right fun b => n (count.pos (P:=fun u : C.Part i => G.Adj x u.val)
      (x:=v) b)
  rw [a,zero_add] at t
  simp only [eq,count.cast] at t
  exact mul_ne_zero (show (C.into j x:ℝ)≠0 by exact_mod_cast pos.ne') (nz y) t

omit [Fintype W] in
theorem same_edge (ex : ∀ x i, ∃ y : W, C.c y=i ∧ G.Adj x y)
    (ed : HasEdgeOrbits G 3) {x y u v : W} (a : G.Adj x y) (q : G.Adj u v)
    (hx : C.c x=C.c u) (hy : C.c y=C.c v) :
    ∃ g : G ≃g G, (g x=u ∧ g y=v) ∨ (g x=v ∧ g y=u) := by
  obtain ⟨f,_,orbit⟩ := ed
  have sep {x y u v} (a : G.Adj x y) (q : G.Adj u v)
      (h : f ⟨s(x,y),a⟩=f ⟨s(u,v),q⟩) :
      (C.c x).val+(C.c y).val=(C.c u).val+(C.c v).val := by
    obtain ⟨g,r⟩ := (orbit ..).mp h
    have e : s(g x,g y) = s(u,v) := congrArg Subtype.val r
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [C.keep,add_comm]
  have all (i : Fin 3) : ∃ b c : Fin 2, b.val+c.val=i.val := by
    fin_cases i
    · exact ⟨0,0,rfl⟩
    · exact ⟨0,1,rfl⟩
    exact ⟨1,1,rfl⟩
  have edge (i : Fin 3) : ∃ b c, G.Adj b c ∧ (C.c b).val+(C.c c).val=i.val := by
    obtain ⟨r,t,h⟩ := all i
    obtain ⟨b,l⟩ := C.onto r
    obtain ⟨c,z,d⟩ := ex b t
    exact ⟨b,c,d,by rw [l,z,h]⟩
  choose b c e z using edge
  let F (i : Fin 3) := f ⟨s(b i,c i),e i⟩
  have inj : Injective F := fun i j h => Fin.ext
    ((z i).symm.trans ((sep (e i) (e j) h).trans (z j)))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj (f ⟨s(x,y),a⟩)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj (f ⟨s(u,v),q⟩)
  have k := sep (e i) a hi
  rw [hx,hy] at k
  have r : i=j := Fin.ext ((z i).symm.trans ((k.trans (sep (e j) q hj).symm).trans (z j)))
  subst j
  obtain ⟨g,s⟩ := (orbit ..).mp (hi.symm.trans hj)
  exact ⟨g,Sym2.eq_iff.mp (congrArg Subtype.val s)⟩

def Three := ∀ {x y u v}, G.Adj x y → G.Adj u v →
    C.c x=C.c u → C.c y=C.c v →
    ∃ g : G ≃g G, (g x=u ∧ g y=v) ∨ (g x=v ∧ g y=u)

theorem three (o : Odd (Fintype.card W)) (nut : IsNut G)
    (ed : HasEdgeOrbits G 3) : Three C := by
  intro u v w z
  refine same_edge C ?_ ed
  intro x i
  obtain ⟨y,a⟩ := Colours.neighbour x (neighbours C o nut x i)
  exact ⟨y.val,y.property,a⟩

end NutPrime
end
end

section
noncomputable section
open Nut19 NutBlocks NutDensity Finset Classical
namespace NutPrime
variable {W : Type} [Fintype W] {G : SimpleGraph W} {D p s : ℕ} (C : Colours G)

theorem part_edges {i : Fin 2} (u v : C.Part i) (j : Fin 2) :
    C.into j u.val=C.into j v.val := by
  obtain ⟨g,h⟩ := C.move u v
  refine count.relabel (C.perm j g) ?_
  intro x
  change G.Adj v.val (g x.val) ↔ _
  rw [←h,g.map_rel_iff]

theorem small_into (maxD : within G D) (i : Fin 2) (x : W) : C.into i x≤D := by
  apply le_trans _ (maxD x)
  apply card_le_card_of_injOn Subtype.val
  · exact fun y h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  exact Subtype.val_injective.injOn

variable [Fact p.Prime]

theorem both_parts (size : Fintype.card W=s*p) (o : Odd (Fintype.card W))
    (nut : IsNut G) (maxD : within G D) (lt : 2*D<p) :
    p ∣ Fintype.card (C.Part 0) := by
  obtain ⟨x⟩ := C.full 0
  obtain ⟨y⟩ := C.full 1
  let a := C.into 1 x.val
  let b := C.into 0 y.val
  have both := count.constant (fun v : C.Part 0 => fun w : C.Part 1 => G.Adj v.val w.val)
    (d:=a) (e:=b) (fun v => part_edges C v x 1) (fun w => by
      refine Eq.trans ?_ (part_edges C w y 0)
      apply count.relabel (Equiv.refl _)
      intro z
      exact G.adj_comm _ _)
  have eq : Fintype.card (C.Part 0)*(a+b) = s*p*b := by
    rw [mul_add,both,← add_mul,C.card 1 0 (by decide),size]
  have dv : p ∣ Fintype.card (C.Part 0)*(a+b) :=
    eq.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left ..) _
  apply ((Fact.out : p.Prime).dvd_mul.mp dv).resolve_right
  intro h
  have u : 0<a := neighbours C o nut x.val 1
  have t : a≤D := small_into C maxD _ _
  have r : b≤D := small_into C maxD _ _
  have := Nat.le_of_dvd (by omega : 0<a+b) h
  omega

end NutPrime
end
end

section
/-! Recovery on large negative primes needs no regularity hypothesis. -/
noncomputable section
open Nut19 NutBlocks NutDensity Finset Classical
namespace NutPrime
variable {W I : Type} [Fintype W] {G : SimpleGraph W} {p D : ℕ}
def boundedOrder (N D : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W), Fintype.card W=N ∧
    ∃ G : SimpleGraph W, IsNut G ∧ HasVertexOrbits G 2 ∧ HasEdgeOrbits G 3 ∧ within G D

end NutPrime
end
end
