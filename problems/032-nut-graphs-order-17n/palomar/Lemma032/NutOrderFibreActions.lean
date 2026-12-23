module

public import Lemma032.NutOrderPrimeOrder

@[expose] public section

section
/-! Level-preserving automorphisms, their orbits and their pointwise kernels. -/
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ}

def elem (g : G ≃g G) : GroupOf G := ⟨g.toEquiv,fun _ _ => g.map_rel_iff⟩

def sparse (p : ℕ) : Prop :=
  p.Prime ∧ ¬4∣p-1 ∧ ¬3∣p-1 ∧ ¬5∣p-1 ∧ ¬7∣p-1

structure Deck (G : SimpleGraph W) (p : ℕ) where
  C : Colours G
  f : W → ZMod p
  m : Fin 2 → ℕ
  size : m 0 + m 1=17
  law : Levels C f m
  nut : IsNut G
  three : Three C
  T : ZMod p → GroupOf G
  zero : T 0=1
  add : ∀ a b, T (a+b)=T a*T b
  raise : ∀ a x, f ((T a).val x)=f x+a
  large : 16 ^ 16 < p
  prime : p.Prime

namespace Deck

variable (D : Deck G p)

theorem small (i) : D.m i ≤ 16 := by
  have := D.size
  have := D.law.positive 0
  have := D.law.positive 1
  fin_cases i
  · change D.m 0≤16; omega
  change D.m 1≤16; omega

theorem cop : Nat.Coprime (D.m 0) (D.m 1) := by
  have dvd : (D.m 0).gcd (D.m 1) ∣ 17 := D.size ▸ Nat.dvd_add (Nat.gcd_dvd_left ..)
    (Nat.gcd_dvd_right ..)
  apply ((by decide : Nat.Prime 17).eq_one_or_self_of_dvd _ dvd).resolve_right
  have := Nat.le_of_dvd (D.law.positive 0) (Nat.gcd_dvd_left (D.m 0) (D.m 1))
  have := D.small 0
  omega

theorem affine (g : GroupOf G) : ∃ u b, u ≠ (0:ZMod p) ∧
    ∀ x, D.f (g.val x)=u*D.f x+b := D.law.affine (iso g)

theorem colour (g : GroupOf G) (x) : D.C.c (g.val x)=D.C.c x := D.C.keep (iso g) x

theorem move {x y} (e : D.C.c x=D.C.c y) : ∃ g : GroupOf G, g.val x=y := by
  obtain ⟨g,h⟩ := (D.C.orbit x y).mp e
  exact ⟨elem g,h⟩

def K : Subgroup (GroupOf G) where
  carrier := {g | ∀ x, D.f (g.val x)=D.f x}
  one_mem' _ := rfl
  mul_mem' := fun {_g h} a b x => (a (h.val x)).trans (b x)
  inv_mem' := fun {g} a x => (a (g.val.symm x)).symm.trans (congrArg D.f (g.val.apply_symm_apply x))

theorem cong (g : GroupOf G) {k} (e : k ∈ D.K) : g*k*g⁻¹∈D.K := by
  intro x
  obtain ⟨u,b,_,a⟩ := D.affine g
  change D.f (g.val (k.val (g.val.symm x)))=D.f x
  rw [a,e _,← a,g.val.apply_symm_apply]

def B (x y : W) := ∃ k∈D.K, k.val x=y
abbrev Block (x) := {y // D.B x y}

theorem self (x) : D.B x x := ⟨1,D.K.one_mem,rfl⟩
theorem sym {x y} : D.B x y → D.B y x := by
  rintro ⟨k,h,rfl⟩
  exact ⟨k⁻¹,D.K.inv_mem h,k.val.symm_apply_apply x⟩

theorem trans {x y z} : D.B x y → D.B y z → D.B x z := by
  rintro ⟨k,h,rfl⟩ ⟨l,t,rfl⟩
  exact ⟨l*k,D.K.mul_mem t h,rfl⟩

theorem same {x y} (b : D.B x y) : D.B x = D.B y := by
  funext t
  exact propext ⟨D.trans (D.sym b),D.trans b⟩

theorem pass (g : GroupOf G) {x y} : D.B x y → D.B (g.val x) (g.val y) := by
  rintro ⟨k,h,rfl⟩
  refine ⟨_,D.cong g h,?_⟩
  change g.val (k.val (g.val.symm (g.val x)))=_
  rw [g.val.symm_apply_apply]

theorem passes (g : GroupOf G) (x y) : D.B x y ↔ D.B (g.val x) (g.val y) := by
  refine ⟨D.pass g,fun h => ?_⟩
  have a := D.pass g⁻¹ h
  exact (show D.B x y by simpa using a)

theorem bf {x y} (h : D.B x y) : D.f x=D.f y := by
  obtain ⟨k,e,rfl⟩ := h
  exact (e _).symm

theorem bc {x y} (h : D.B x y) : D.C.c x=D.C.c y := by
  obtain ⟨k,_,rfl⟩ := h
  exact (D.colour k _).symm

theorem hold (x) (k) (e : k∈D.K) : D.B x (k.val x) := ⟨k,e,rfl⟩

def N (x : W) : Subgroup (GroupOf G) where
  carrier := {g | g∈D.K ∧ ∀ y, D.B x y → g.val y=y}
  one_mem' := ⟨D.K.one_mem,fun _ _ => rfl⟩
  mul_mem' := fun {g _h} a b => ⟨D.K.mul_mem a.1 b.1,fun y e =>
    (congrArg g.val (b.2 y e)).trans (a.2 y e)⟩
  inv_mem' := fun {g} a => ⟨D.K.inv_mem a.1,fun y e => g.val.symm_apply_eq.mpr (a.2 y e).symm⟩

theorem equal {x y} (h : D.B x y) : D.N x=D.N y := by
  ext g
  change (_ ∧ ∀ z, D.B x z → g.val z=z) ↔ (_ ∧ ∀ z, D.B y z → g.val z=z)
  rw [D.same h]

end Deck
end NutPrime
end
end

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

abbrev Level (i : Fin 2) (z : ZMod p) := {w : W // D.C.c w=i ∧ D.f w=z}

theorem cards (i z) : Fintype.card (D.Level i z) = D.m i := by
  let e : D.Level i z ≃ {v : D.C.Part i // D.f v.val=z} :=
    ⟨fun y => ⟨⟨y.val,y.property.1⟩,y.property.2⟩,fun t =>
      ⟨t.val.val,t.val.property,t.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_subtype,← Levels.count_filter,D.law.flat]

def into (x) (t : D.Block x) : D.Level (D.C.c x) (D.f x) :=
  ⟨t.val,(D.bc t.property).symm,(D.bf t.property).symm⟩

theorem bound (x) : Fintype.card (D.Block x) ≤ 16 := by
  have e : Function.Injective (D.into x) := fun _ _ a =>
    Subtype.ext (congrArg (fun y : D.Level (D.C.c x) (D.f x) => y.val) a)
  exact (Fintype.card_le_of_injective _ e).trans ((D.cards ..).trans_le (D.small _))

def carry (g : GroupOf G) (x) : D.Block x ≃ D.Block (g.val x) :=
  g.val.subtypeEquiv (D.passes g x)

theorem constant {x y} (e : D.C.c x=D.C.c y) :
    Fintype.card (D.Block x)=Fintype.card (D.Block y) := by
  obtain ⟨g,rfl⟩ := D.move e
  exact Fintype.card_congr (D.carry g x)

theorem divides (x) : Fintype.card (D.Block x) ∣ D.m (D.C.c x) := by
  let F := D.Level (D.C.c x) (D.f x)
  let h := fun y : F => D.B y.val
  let Q := Set.range h
  let : Fintype Q := Fintype.ofFinite _
  have cls (r : Q) : count (fun y : F => h y=r.val) = Fintype.card (D.Block x) := by
    obtain ⟨r,⟨y,rfl⟩⟩ := r
    have u (t : F) : h t = h y ↔ D.B y.val t.val :=
      ⟨fun e => by change D.B t.val=D.B y.val at e;rw [←e]; exact D.self _,
        fun e => (D.same e).symm⟩
    let e : {t : F // h t=h y} ≃ D.Block y.val :=
      ⟨fun t => ⟨t.val.val,(u _).mp t.property⟩,fun z =>
        ⟨⟨z.val,(D.bc z.property).symm.trans y.property.1,
          (D.bf z.property).symm.trans y.property.2⟩,(u _).mpr z.property⟩,
        fun _ => rfl,fun _ => rfl⟩
    refine Eq.trans ?_ ((Fintype.card_congr e).trans (D.constant y.property.1))
    rw [Fintype.card_subtype,← Levels.count_filter]
  have l := count.constant (fun y : F => fun r : Q => h y = r.val)
    (d:=1) (fun y => card_eq_one.mpr ⟨⟨h y,y,rfl⟩,by ext r; simp [Subtype.ext_iff,eq_comm]⟩) cls
  rw [mul_one,mul_comm] at l
  exact ⟨Fintype.card Q,(D.cards _ (D.f x)).symm.trans l⟩

def perm (x) (k : GroupOf G) (e : k∈D.K) : Equiv.Perm (D.Block x) :=
  k.val.subtypeEquiv (fun y => by have w := D.passes k x y; rw [←D.same (D.hold x k e)] at w; exact w)

theorem cross {x y} (ne : D.C.c x≠D.C.c y) {u v} (e : D.B x u) (l : D.B y v) :
    G.Adj u v ↔ G.Adj x y := by
  have cop : Nat.Coprime (D.m (D.C.c x)) (D.m (D.C.c y)) := by
    have z : (D.C.c x=0 ∧ D.C.c y=1) ∨ (D.C.c x=1 ∧ D.C.c y=0) := by omega
    rcases z with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b];exact D.cop
    rw [a,b];exact D.cop.symm
  have r := Nat.Coprime.of_dvd (D.divides x) (D.divides y) cop
  refine Eq.to_iff (flat (fun a : D.Block x => fun b : D.Block y => G.Adj a.val b.val)
    r ?_ ?_ ⟨x,D.self x⟩ ⟨u,e⟩ ⟨y,D.self y⟩ ⟨v,l⟩)
  · intro a i
    obtain ⟨k,m,t⟩ := D.trans (D.sym a.property) i.property
    exact ⟨D.perm y k m,fun b => propext (by
      rw [←t];exact (k.property _ _).symm)⟩
  intro a i
  obtain ⟨k,m,t⟩ := D.trans (D.sym a.property) i.property
  exact ⟨D.perm x k m,fun b => propext (by
    rw [←t];exact (k.property _ _).symm)⟩

end NutPrime.Deck
end
end

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

theorem conjugate {x k} (h : k∈D.N x) (g : GroupOf G) : g*k*g⁻¹∈D.N (g.val x) := by
  refine ⟨D.cong g h.1,fun y t => ?_⟩
  have a : D.B x (g.val.symm y) := (D.passes g ..).mpr (by rwa [g.val.apply_symm_apply])
  change g.val (k.val (g.val.symm y))=y
  rw [h.2 _ a,g.val.apply_symm_apply]

theorem kernel_iff (g k : GroupOf G) (x) : g*k*g⁻¹∈D.N (g.val x) ↔ k∈D.N x := by
  refine ⟨fun e => ?_,fun h => D.conjugate h g⟩
  have a := D.conjugate e g⁻¹
  simpa [mul_assoc] using a

theorem map_eq {x y} (g : GroupOf G) (e : D.N x=D.N y) :
    D.N (g.val x)=D.N (g.val y) := by
  ext k
  obtain ⟨t,rfl⟩ := (MulAut.conj g).surjective k
  rw [MulAut.conj_apply,D.kernel_iff,D.kernel_iff,e]

theorem normal {z k g} (e : k∈D.N z) (h : g∈D.K) : g*k*g⁻¹∈D.N z := by
  rw [D.equal (D.hold z g h)]
  exact D.conjugate e g

theorem n_card {x y} (c : D.C.c x=D.C.c y) : Nat.card (D.N x)=Nat.card (D.N y) := by
  obtain ⟨g,rfl⟩ := D.move c
  exact Nat.card_congr ((MulAut.conj g).toEquiv.subtypeEquiv (p:=fun k => k∈D.N x)
    (q:=fun k => k∈D.N (g.val x)) (fun k => (D.kernel_iff g k x).symm))

theorem acts {x y} (c : D.C.c x=D.C.c y) (ne : D.N x≠D.N y) :
    ∃ k∈D.N y, k.val x≠x := by
  by_contra! h
  have e : D.N y ≤ D.N x := by
    intro k hk
    refine ⟨hk.1,fun z t => ?_⟩
    obtain ⟨g,a,rfl⟩ := t
    have w := h _ (D.normal hk (D.K.inv_mem a))
    rw [inv_inv] at w
    change g.val.symm (k.val (g.val x))=x at w
    exact g.val.symm_apply_eq.mp w
  exact ne (Subgroup.eq_of_le_of_card_ge e (D.n_card c).le).symm

def Q (x y : W) := fun t => ∃ g∈D.N y, g.val x=t

theorem q_block {x y t} (h : D.Q x y t) : D.B x t := by
  obtain ⟨g,r,rfl⟩ := h; exact D.hold x g r.1

theorem q_fix {x y z} (e : D.B y z) : D.Q x y=D.Q x z := by
  unfold Q;rw [D.equal e]

theorem q_pass {x y t} (h : D.Q x y t) (g : GroupOf G) :
    D.Q (g.val x) (g.val y) (g.val t) := by
  obtain ⟨k,e,rfl⟩ := h
  refine ⟨_,D.conjugate e g,?_⟩
  change g.val (k.val (g.val.symm (g.val x)))=_
  rw [g.val.symm_apply_apply]

theorem q_preserve {x y t} (g : GroupOf G) :
    D.Q (g.val x) (g.val y) (g.val t) ↔ D.Q x y t := by
  refine ⟨fun h => ?_,fun e => D.q_pass e g⟩
  simpa using D.q_pass h g⁻¹

theorem q_adj {x y t} (h : D.Q x y t) : G.Adj y t ↔ G.Adj y x := by
  obtain ⟨g,e,rfl⟩ := h
  have a := g.property y x
  rwa [e.2 y (D.self y)] at a

end NutPrime.Deck
end
end

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

def slope (g : GroupOf G) (u : ZMod p) :=
   ∀ x y, D.f (g.val y)-D.f (g.val x)=u*(D.f y-D.f x)

def binary := ∀ (g : GroupOf G) (u : ZMod p), D.slope g u → u=1 ∨ u= -1

class Slim : Prop where
  narrow : sparse p ∨ D.binary

def half (p : ℕ) := if sparse p then (p-1)/2 else 1

include D in
theorem split_p (h : sparse p) : 2 * half p = p-1 ∧ Odd (half p) ∧ 1 < half p := by
  have u : ¬4∣p-1 := h.2.1
  have t := D.large
  have o := Nat.odd_iff.mp (D.prime.odd_of_ne_two (by omega))
  rw [half,ite_eq_left h]
  rw [Nat.odd_iff]
  omega

theorem half_odd (D : Deck G p) : Odd (half p) := by
  by_cases h : sparse p
  · exact (D.split_p h).2.1
  rw [half,ite_eq_right h]
  decide

theorem at_sign [sl : D.Slim] (u : ZMod p) (ne : u≠0) {g} (s : D.slope g u) : u^half p=1 ∨ u^half p= -1 := by
  let : Fact p.Prime := ⟨D.prime⟩
  by_cases h : sparse p
  swap
  · rw [half,ite_eq_right h,pow_one]
    exact sl.narrow.resolve_left h g u s
  apply sq_eq_one_iff.mp
  rw [←pow_mul,mul_comm,(D.split_p h).1,ZMod.pow_card_sub_one_eq_one ne]

include D in
theorem exponent : ∃ k : ℕ, Nat.factorial 16 ∣ (1+k*half p)*143 := by
  by_cases h : sparse p
  swap
  · rw [half,ite_eq_right h]
    exact ⟨Nat.factorial 16-1,by decide⟩
  let M : ℕ := 2^15*3^6*5^3*7^2
  have y : M*143=Nat.factorial 16 := by decide
  obtain ⟨_,_,n3,n5,n7⟩ := id h
  have dv : half p ∣ p-1 := ⟨2,by rw [mul_comm,(D.split_p h).1]⟩
  have cop : M.Coprime (half p) :=
    ((((Nat.coprime_two_left.mpr (D.split_p h).2.1).pow_left 15).mul_left
      (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (fun t => n3 (t.trans dv))).pow_left 6)
      ).mul_left (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
        (fun t => n5 (t.trans dv))).pow_left 3)).mul_left
        (((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr
          (fun t => n7 (t.trans dv))).pow_left 2)
  obtain ⟨e,l,hmod⟩ := Nat.chineseRemainder cop 0 1
  have pos : 1≤e := by
    change e%half p = 1%half p at hmod
    rw [Nat.mod_eq_of_lt (D.split_p h).2.2] at hmod
    exact hmod ▸ Nat.mod_le e (half p)
  obtain ⟨k,r⟩ := (Nat.modEq_iff_dvd' pos).mp hmod.symm
  refine ⟨k,?_⟩
  rw [← y,show 1+k*half p=e by rw [mul_comm k,←r];omega]
  exact Nat.mul_dvd_mul_right (Nat.modEq_zero_iff_dvd.mp l) _

theorem period {X : Type} [Fintype X] (s : Fintype.card X≤16) (g : Equiv.Perm X)
    {e : ℕ} (a : Nat.factorial 16∣e*143) : (g^e)^143=1 := by
  rw [← pow_mul,←orderOf_dvd_iff_pow_eq_one]
  apply (orderOf_dvd_card (x:=g)).trans
  rw [Fintype.card_perm]
  exact (Nat.factorial_dvd_factorial s).trans a

theorem slopes (g : GroupOf G) : ∃ u, u≠0 ∧ D.slope g u := by
  obtain ⟨u,b,n,t⟩ := D.affine g
  exact ⟨u,n,fun x y => by rw [t,t,add_sub_add_right_eq_sub,mul_sub]⟩

theorem power {g u} (e : D.slope g u) (k : ℕ) : D.slope (g^k) (u^k) := by
  induction k with
  | zero => intro x y;rw [pow_zero,pow_zero,one_mul];rfl
  | succ k ih =>
    intro x y
    rw [pow_succ',pow_succ',mul_assoc,←ih x y]
    exact e _ _

theorem combine {g h u v} (a : D.slope g u) (b : D.slope h v) :
    D.slope (g*h) (u*v) := by
  intro x y
  rw [mul_assoc,← b]
  exact a _ _

theorem same_slope {g h u x} (a : D.slope g u) (b : D.slope h u)
    (e : D.f (g.val x)=D.f (h.val x)) (y : W) : D.B (g.val y) (h.val y) := by
  have t (v : W) : D.f (g.val v)=D.f (h.val v) :=
    sub_left_inj.mp (show D.f (g.val v)-D.f (h.val x)=D.f (h.val v)-D.f (h.val x) from by
      have r := (a x v).trans (b x v).symm; rwa [e] at r)
  refine ⟨h*g⁻¹,?_,?_⟩
  · intro v
    change D.f (h.val (g.val.symm v))=D.f v
    rw [←t,g.val.apply_symm_apply]
  change h.val (g.val.symm (g.val y))=_
  rw [g.val.symm_apply_apply]

end NutPrime.Deck
end
end

section
/-! An order-11 or order-13 normalizer on at most sixteen letters acts trivially
on the suborbits at a fixed letter. -/

noncomputable section
open Classical Function MulAction
namespace NutPrime

private theorem overlap {q : ℕ} (caseq : q = 11 ∨ q = 13) {X : Type} [Fintype X] (n : Fintype.card X ≤ 16)
    {u v : Fin q → X} (hu : Injective u) (hv : Injective v) :
    ∃ i j, u i = v j := by
  by_contra! disj
  have inj : Injective (Sum.elim u v) := by
    rintro (i | i) (j | j) eq
    · exact congrArg Sum.inl (hu eq)
    · exact (disj i j eq).elim
    · exact (disj j i eq.symm).elim
    · exact congrArg Sum.inr (hv eq)
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_sum, Fintype.card_fin] at h
  omega

/-- A group of order at most sixteen cannot have an automorphism of order 11 or 13.
Its fixed subgroup would have order one, leaving the elements of orders two
and an odd prime in the same cycle. -/
private theorem noLargeAut {q : ℕ} (caseq : q = 11 ∨ q = 13) {G : Type} [Group G] [Fintype G] (n : Fintype.card G ≤ 16)
    (b : G →* G) (inj : Injective b) (period : ∀ g, b^[q] g = g) (z : G)
    (moved : b z ≠ z) : False := by
  let : Fact (Nat.Prime q) := ⟨by rcases caseq with rfl|rfl <;> decide⟩
  let f : Equiv.Perm G := Equiv.ofBijective b ⟨inj, Finite.surjective_of_injective inj⟩
  have ordf : orderOf f = q := by
    apply orderOf_eq_prime
    · ext g
      rw [Equiv.Perm.coe_pow]
      exact period g
    · intro h
      exact moved (congrArg (fun a : Equiv.Perm G => a z) h)
  have cyc : f.IsCycle := Equiv.Perm.isCycle_of_prime_order'
    (by rw [ordf]; exact Fact.out) (by rw [ordf]; omega)
  let K := b.eqLocus (MonoidHom.id G)
  have size : Fintype.card K = Fintype.card G - q := by
    have e : Fintype.card K = (f.supportᶜ).card := by
      apply Fintype.card_of_subtype
      intro g
      rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not]
      rfl
    rw [e, Finset.card_compl, ← cyc.orderOf, ordf]
  have dv := K.card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at dv
  have pos := Fintype.card_pos (α := K)
  have dt : Fintype.card K ∣ q := by
    rw [show q = Fintype.card G - Fintype.card K by omega]
    exact Nat.dvd_sub dv (dvd_refl _)
  have one := (show Nat.Prime q by rcases caseq with rfl|rfl <;> decide).eq_one_or_self_of_dvd _ dt
  have bot : K = ⊥ := K.eq_bot_of_card_eq (by rw [Nat.card_eq_fintype_card]; omega)
  have moves (g : G) (h : orderOf g ≠ 1) : f g ≠ g := by
    intro eq
    have mem : g ∈ K := eq
    rw [bot, Subgroup.mem_bot] at mem
    exact h (by rw [mem, orderOf_one])
  have ord (i : ℕ) (g : G) : orderOf ((f ^ i) g) = orderOf g := by
    induction i with
    | zero => rw [pow_zero]; rfl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (orderOf_injective b inj _).trans ih
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card 2 (show 2 ∣ Fintype.card G by omega)
  obtain ⟨l,hl,pl,dl⟩ : ∃ l : ℕ, 2<l ∧ l.Prime ∧ l ∣ Fintype.card G := by
    rcases caseq with e|e
    · exact ⟨3,by decide,by decide,by omega⟩
    exact ⟨7,by decide,by decide,by omega⟩
  let : Fact l.Prime := ⟨pl⟩
  obtain ⟨d, hd⟩ := exists_prime_orderOf_dvd_card l dl
  obtain ⟨i, hi⟩ := (cyc.sameCycle (moves a (by omega)) (moves d (by omega))).exists_nat_pow_eq
  have h := ord i a
  rw [hi, ha, hd] at h
  omega

/-- A moved orbit of the point stabilizer would supply at least eleven singleton
orbits. Their translates intersect, forcing all point stabilizers to agree. -/
private theorem equalStabilizers {q : ℕ} (caseq : q = 11 ∨ q = 13) {X G : Type} [Fintype X] [Group G] [Fintype G]
    [MulAction G X] (tr : ∀ x y : X, ∃ g : G, g • x = y) (n : Fintype.card X ≤ 16)
    (α : Equiv.Perm X) (hp : α ^ q = 1) (b : G →* G) (inj : Injective b)
    (act : ∀ g z, b g • α z = α (g • z)) (x : X) (fix : α x = x) (y : X)
    (bad : α y ∉ orbit (stabilizer G x) y) :
    ∀ z : X, stabilizer G z = stabilizer G x := by
  let H := stabilizer G x
  let t : H → H := fun g => ⟨b g.val, by
    have e := act g.val x
    rw [show g.val • x = x from g.property, fix] at e
    exact e⟩
  have onto : Surjective t := Finite.surjective_of_injective (by
    intro g h eq
    exact Subtype.ext (inj (congrArg (fun a : H => a.val) eq)))
  let T : Set X → Set X := fun S => α '' S
  have sem : Semiconj (orbit H) α T := by
    intro z
    apply Set.ext
    intro w
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨h, rfl⟩ := onto g
      exact ⟨h • z, ⟨h, rfl⟩, (act h.val z).symm⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨t g, act g.val z⟩
  have per : IsPeriodicPt T q (orbit H y) := by
    change T^[q] (orbit H y) = orbit H y
    rw [← sem.iterate_right q y, ← Equiv.Perm.coe_pow, hp]
    rfl
  have len : minimalPeriod T (orbit H y) = q := by
    apply ((show Nat.Prime q by rcases caseq with rfl|rfl <;> decide).eq_one_or_self_of_dvd _ per.minimalPeriod_dvd).resolve_left
    intro eq
    exact bad (orbit_eq_iff.mp ((sem y).trans (minimalPeriod_eq_one_iff_isFixedPt.mp eq)))
  let u (z : X) (i : Fin q) := α^[i.val] z
  have sep (z : X) (hz : z ∈ orbit H y) (w : X) (hw : w ∈ orbit H y)
      (i j : Fin q) (h : u z i = u w j) : i = j := by
    have e := congrArg (orbit H) h
    change orbit H (α^[i.val] z) = orbit H (α^[j.val] w) at e
    rw [sem.iterate_right i.val z, sem.iterate_right j.val w,
      orbit_eq_iff.mpr hz, orbit_eq_iff.mpr hw] at e
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (show i.val < minimalPeriod T (orbit H y) by rw [len]; exact i.isLt)
      (show j.val < minimalPeriod T (orbit H y) by rw [len]; exact j.isLt)).mp e)
  have ui (z : X) (hz : z ∈ orbit H y) : Injective (u z) :=
    fun i j => sep z hz z hz i j
  have uy := ui y (mem_orbit_self _)
  have single (i : ℕ) : orbit H (α^[i] y) = {α^[i] y} := by
    induction i with
    | zero =>
      change orbit H y = {y}
      apply Set.ext
      intro z
      constructor
      · intro hz
        obtain ⟨j, k, eq⟩ := overlap caseq n (ui z hz) uy
        have jk := sep z hz y (mem_orbit_self _) j k eq
        subst k
        exact (α.injective.iterate j.val) eq
      · intro h
        rw [Set.mem_singleton_iff] at h
        rw [h]
        exact mem_orbit_self _
    | succ i ih =>
      rw [iterate_succ_apply', sem _, ih]
      exact Set.image_singleton
  have same (i : Fin q) : stabilizer G (u y i) = H := by
    obtain ⟨g, hg⟩ := tr x (u y i)
    symm
    apply Subgroup.eq_of_le_of_card_ge
    · intro k hk
      have mem : k • u y i ∈ orbit H (u y i) := ⟨⟨k, hk⟩, rfl⟩
      rw [show orbit H (u y i) = {u y i} from single i.val] at mem
      exact mem
    · exact (Nat.card_congr (stabilizerEquivStabilizer hg.symm).toEquiv).ge
  intro z
  obtain ⟨g, rfl⟩ := tr x z
  have gi : Injective (fun i => g • u y i) := fun _ _ h => uy ((smul_left_cancel_iff g).mp h)
  obtain ⟨i, j, eq⟩ := overlap caseq n gi uy
  change g • u y i = u y j at eq
  have he : stabilizer G (g • u y i) = stabilizer G (g • x) := by
    rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj]
    exact congrArg (fun S : Subgroup G => S.map (MulAut.conj g).toMonoidHom) (same i)
  exact he.symm.trans ((congrArg (stabilizer G) eq).trans (same j))

private theorem long_cycle {q : ℕ} (caseq : q = 11 ∨ q = 13) {X : Type} [Fintype X] (L : Subgroup (Equiv.Perm X))
    (tr : ∀ x y, ∃ k ∈ L, k x = y) (n : Fintype.card X ≤ 16)
    (α : Equiv.Perm X) (x : X) (fix : α x = x) (hp : α ^ q = 1)
    (norm : ∀ k ∈ L, α * k * α⁻¹ ∈ L) (y : X) :
    ∃ k ∈ L, k x = x ∧ k y = α y := by
  by_contra bad
  have tr' (z w : X) : ∃ g : L, g • z = w := by
    obtain ⟨k, m, e⟩ := tr z w
    exact ⟨⟨k, m⟩, e⟩
  let b : L →* L :=
    { toFun := fun g => ⟨α * g.val * α⁻¹, norm g.val g.property⟩
      map_one' := Subtype.ext ((MulAut.conj α).map_one)
      map_mul' := fun g h => Subtype.ext ((MulAut.conj α).map_mul g.val h.val) }
  have inj : Injective b := by
    intro g h eq
    exact Subtype.ext ((MulAut.conj α).injective (congrArg (fun a : L => a.val) eq))
  have act (g : L) (z : X) : b g • α z = α (g • z) := by
    change α (g.val (α.symm (α z))) = α (g.val z)
    rw [α.symm_apply_apply]
  have same := equalStabilizers caseq tr' n α hp b inj act x fix y (by
    rintro ⟨g, h⟩
    exact bad ⟨g.val.val, g.val.property, g.property, h⟩)
  let e : L → X := fun g => g • x
  have ei : Injective e := by
    intro g h eq
    have mem : h⁻¹ * g ∈ stabilizer L x := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      exact eq
    apply Subtype.ext
    apply Equiv.ext
    intro z
    rw [← same z, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at mem
    exact mem
  have sem : Semiconj e b α := fun g => by
    have h := act g x
    rw [fix] at h
    exact h
  have period (k : L) : b^[q] k = k := by
    apply ei
    rw [sem.iterate_right q k, ← Equiv.Perm.coe_pow, hp]
    rfl
  obtain ⟨g, hg⟩ := tr' x y
  apply noLargeAut caseq ((Fintype.card_le_of_injective e ei).trans n) b inj period g
  intro h
  have hy : y = α y := by
    have he := sem g
    rw [h, show e g = y from hg] at he
    exact he
  exact bad ⟨1, L.one_mem, rfl, hy⟩

/-- Split 144 = 66 + 78 into multiples of 11 and 13. -/
theorem preserve_orbit {X : Type} [Fintype X] (L : Subgroup (Equiv.Perm X))
    (tr : ∀ x y, ∃ k ∈ L, k x = y) (n : Fintype.card X ≤ 16)
    (α : Equiv.Perm X) (x : X) (fix : α x = x) (hp : α ^ 143 = 1)
    (norm : ∀ k ∈ L, α * k * α⁻¹ ∈ L) (y : X) :
    ∃ k ∈ L, k x = x ∧ k y = α y := by
  have fact (e : ℕ) : (α^e) x = x := by
    rw [Equiv.Perm.coe_pow]
    exact Function.iterate_fixed fix _
  have norms (e : ℕ) : ∀ k∈L, α^e*k*(α^e)⁻¹ ∈ L := by
    induction e with
    | zero => simp
    | succ e ih =>
      intro k t
      rw [pow_succ',mul_inv_rev,← mul_assoc,mul_assoc α (α^e) k,mul_assoc α (α^e*k)]
      exact norm _ (ih k t)
  have step {e d : ℕ} (h : 143 ∣ e*d) : (α^e)^d=1 := by
    rw [←pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr hp).trans h)
  obtain ⟨k,l,a,b⟩ := long_cycle (q:=13) (by decide) L tr n (α^66) x (fact _) (step (by decide))
    (norms _) y
  obtain ⟨j,s,u,t⟩ := long_cycle (q:=11) (by decide) L tr n (α^78) x (fact _) (step (by decide))
    (norms _) ((α^66) y)
  refine ⟨j*k,L.mul_mem s l,by rw [Equiv.Perm.mul_apply,a,u],?_⟩
  rw [Equiv.Perm.mul_apply,b,t,← Equiv.Perm.mul_apply,← pow_add,
    show (78+66:ℕ)=143+1 by decide,pow_succ,hp,one_mul]

end NutPrime
end
end

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

def localGroup (x : W) : Subgroup (Equiv.Perm (D.Block x)) where
  carrier := {u | ∃ k∈D.K, ∀ t : D.Block x, (u t).val=k.val t.val}
  one_mem' := ⟨1,D.K.one_mem,fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨g,m,h⟩ ⟨k,u,t⟩
    refine ⟨g*k,D.K.mul_mem m u,fun w => ?_⟩
    exact (h (b w)).trans (congrArg g.val (t w))
  inv_mem' := by
    rintro a ⟨k,m,h⟩
    refine ⟨k⁻¹,D.K.inv_mem m,fun w => ?_⟩
    change _=k.val.symm w.val
    rw [Equiv.eq_symm_apply]
    have t := h (a.symm w)
    rw [a.apply_symm_apply] at t
    exact t.symm

theorem ltrans (x) (a b : D.Block x) : ∃ k∈D.localGroup x, k a=b := by
  obtain ⟨g,h,t⟩ := D.trans (D.sym a.property) b.property
  exact ⟨D.perm x g h,⟨g,h,fun _ => rfl⟩,Subtype.ext t⟩

def restrictAt {x} (g : GroupOf G) (fix : g.val x=x) : Equiv.Perm (D.Block x) :=
  g.val.subtypeEquiv (fun y => by have w := D.passes g x y; rwa [fix] at w)

omit [Fintype W] in
theorem pow_move {X : Type} {r : X → W} {g : GroupOf G} {a : Equiv.Perm X}
    (e : ∀ t, r (a t)=g.val (r t)) (k : ℕ) (t) :
    r ((a^k) t) = (g^k).val (r t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ']
    exact (e _).trans (congrArg g.val ih)

omit [Fintype W] in
theorem pow_fix {x} {g : GroupOf G} (fix : g.val x=x) (k : ℕ) :
    (g^k).val x=x := by
  rw [Subgroup.coe_pow,Equiv.Perm.coe_pow]
  exact Function.iterate_fixed fix _

theorem norm {g : GroupOf G} {x} (α : Equiv.Perm (D.Block x))
    (a : ∀ t : D.Block x, (α t).val=g.val t.val)
    (b : Equiv.Perm (D.Block x)) (h : b∈D.localGroup x) :
    α*b*α⁻¹ ∈ D.localGroup x := by
  obtain ⟨k,m,e⟩ := h
  refine ⟨_,D.cong g m,fun t => ?_⟩
  change (α (b (α.symm t))).val=g.val (k.val (g.val.symm t.val))
  have v : (α.symm t).val=g.val.symm t.val := by
    rw [Equiv.eq_symm_apply,← a,α.apply_symm_apply]
  rw [a,e,v]

theorem reduce {g : GroupOf G} {x} (fix : g.val x=x)
    {e : ℕ} (h : Nat.factorial 16∣e*143) (y) :
    D.Q x ((g^e).val y)=D.Q x y := by
  let b := D.restrictAt g fix
  let α := b^e
  let X : D.Block x := ⟨x,D.self _⟩
  have a (t : D.Block x) : (α t).val=(g^e).val t.val :=
    pow_move (r:=Subtype.val) (a:=b) (g:=g) (fun _ => rfl) e _
  have fixed : α X=X := Subtype.ext ((a X).trans (pow_fix fix e))
  have pass := preserve_orbit _ (D.ltrans x) (D.bound x) α X fixed (period (D.bound x) b h)
    (D.norm α a)
  funext z
  by_cases mem : D.B x z
  · let t : D.Block x := ⟨z,mem⟩
    obtain ⟨l,⟨k,m,s⟩,v,w⟩ := pass (α.symm t)
    have kx : k.val x=x := (s X).symm.trans (congrArg Subtype.val v)
    have kz : k.val (α.symm t).val=z := by rw [←s,w,α.apply_symm_apply]
    have gz : (g^e).val (α.symm t).val=z := by rw [←a,α.apply_symm_apply]
    have l := D.q_preserve (x:=x) (y:=y) (t:=(α.symm t).val) (g^e)
    have r := D.q_preserve (x:=x) (y:=y) (t:=(α.symm t).val) k
    rw [pow_fix fix e,gz] at l
    rw [kx,kz,←D.q_fix (D.hold y k m)] at r
    exact propext (l.trans r.symm)
  exact propext (iff_of_false (mt (D.q_block) mem) (mt (D.q_block) mem))

theorem odd_fix [D.Slim] {g : GroupOf G} {x u} (fix : g.val x=x) (s : D.slope g u)
    (odd : u^half p=1) (y) : D.Q x (g.val y)=D.Q x y := by
  obtain ⟨k,e⟩ := D.exponent
  have a := D.power s (1+k*half p)
  rw [pow_add u,pow_one,show u^(k*half p)=(u^half p)^k by rw [←pow_mul,mul_comm],odd,one_pow,mul_one] at a
  rw [← D.reduce fix e y]
  exact D.q_fix (D.same_slope (x:=x) s a (by rw [fix,pow_fix fix]) _)

end NutPrime.Deck
end
end

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

open Function

theorem ties {g : GroupOf G} {x : W} (many : 1<Fintype.card (D.Block x))
    (fix : D.f (g.val x)=D.f x) {e} (ex : Nat.factorial 16 ∣ e*143) :
    D.B x ((g^e).val x) := by
  let L := D.Level (D.C.c x) (D.f x)
  let : Fact p.Prime := ⟨D.prime⟩
  have stay (v) : (D.C.c v=D.C.c x ∧ D.f v=D.f x) ↔
      (D.C.c (g.val v)=D.C.c x ∧ D.f (g.val v)=D.f x) := by
    rw [D.colour]
    have h := D.affine g
    obtain ⟨a,b,n,l⟩ := h
    have t : D.f v=D.f x ↔ D.f (g.val v)=D.f x := by
      calc
        _ ↔ D.f (g.val v)=D.f (g.val x) := by
          rw [l,l,add_left_inj,mul_right_inj' n]
        _ ↔ _ := by rw [fix]
    rw [t]
  let π : Equiv.Perm L := g.val.subtypeEquiv stay
  let α := π^e
  let a := g^e
  let r : L := ⟨x,rfl,rfl⟩
  have go (v : L) : (α v).val = a.val v.val :=
    pow_move (g:=g) (a:=π) (r:=Subtype.val) (fun _ => rfl) e v
  have walk (k) (v : L) : ((α^k) v).val = (a^k).val v.val :=
    pow_move go k v
  have pow : (a^143).val x=x := by
    rw [show x = r.val from rfl,← walk 143 r,
      show α^143=1 from period ((D.cards ..).trans_le (D.small _)) π ex]
    rfl
  by_contra no
  let F := fun R : W → Prop => fun v => R (a.val.symm v)
  have comp (i) : F^[i] (D.B x) = D.B ((a^i).val x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',ih,pow_succ']
      funext v
      exact propext ((D.passes a _ _).trans (by rw [a.val.apply_symm_apply];rfl))
  have step : IsPeriodicPt F 143 (D.B x) := (comp 143).trans (congrArg D.B pow)
  have len : 11 ≤ minimalPeriod F (D.B x) := by
    have dv := step.minimalPeriod_dvd
    by_contra! lt
    have h : minimalPeriod F (D.B x)=1 := by
      generalize minimalPeriod F (D.B x) = d at *
      interval_cases d <;> first | rfl | contradiction
    have t := minimalPeriod_eq_one_iff_isFixedPt.mp h
    have eq : D.B x = D.B (a.val x) := t.symm.trans ((comp 1).trans (by rw [pow_one]))
    apply no
    change D.B x (a.val x)
    rw [eq]
    exact D.self _
  let φ := fun z : Fin 11 × D.Block x => (α^z.1.val) (D.into x z.2)
  have inj : Injective φ := by
    rintro ⟨i,l⟩ ⟨j,b⟩ h
    have atpoint (i : Fin 11) (l : D.Block x) :
        F^[i.val] (D.B x)=D.B (φ (i,l)).val := by
      rw [comp]
      exact D.same (by
        change D.B _ ((α^i.val) (D.into x l)).val
        rw [walk]
        exact D.pass _ l.property)
    have k : i=j := Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (show i.val<minimalPeriod F (D.B x) from i.isLt.trans_le len)
      (show j.val<minimalPeriod F (D.B x) from j.isLt.trans_le len)).mp
      ((atpoint i l).trans ((congrArg (fun v : L => D.B v.val) h).trans (atpoint j b).symm)))
    subst j
    have t := (α^i.val).injective h
    exact Prod.ext rfl (Subtype.ext (congrArg (fun y : L => y.val) t))
  have lt := (Fintype.card_le_of_injective φ inj).trans
    ((D.cards _ _).trans_le (D.small _))
  rw [Fintype.card_prod,Fintype.card_fin] at lt
  omega

end NutPrime.Deck
end
end

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

def Reflection (x : W) := ∃ r : GroupOf G, r.val x=x ∧ D.slope r (-1)

theorem one_level [D.Slim] {x y} (many : 1<Fintype.card (D.Block x)) (r : D.Reflection x)
    (c : D.C.c x=D.C.c y) (l : D.f x=D.f y) : D.B x y := by
  obtain ⟨g,rfl⟩ := D.move c
  obtain ⟨u,n,t⟩ := D.slopes g
  obtain ⟨k,h⟩ := D.exponent
  have e := D.ties many l.symm h
  have eq := D.bf e
  have sp := D.power t (1+k*half p)
  rw [pow_add u,pow_one,show u^(k*half p)=(u^half p)^k by rw [←pow_mul,mul_comm]] at sp
  have s : (u^half p)^k=1 ∨ (u^half p)^k= -1 := by
    rcases D.at_sign u n t with z|z
    · simp [z]
    rw [z]
    rcases Nat.even_or_odd k with ev|od
    · exact .inl (by rw [ev.neg_pow,one_pow])
    exact .inr (by rw [od.neg_pow,one_pow])
  rcases s with a|a
  · rw [a,mul_one] at sp
    exact D.trans e (D.same_slope (x:=x) sp t (eq.symm.trans l) x)
  rw [a] at sp
  obtain ⟨r,v,sl⟩ := r
  have w := D.combine t sl
  have b : (g*r).val x=g.val x := congrArg g.val v
  have q := D.same_slope (x:=x) sp w (eq.symm.trans (l.trans (congrArg D.f b.symm))) x
  rw [b] at q
  exact D.trans e q

theorem k_slope {k} (h : k∈D.K) : D.slope k 1 := by
  intro x y
  rw [h _,h _,one_mul]

theorem t_slope (a) : D.slope (D.T a) 1 := by
  intro x y
  rw [D.raise,D.raise,add_sub_add_right_eq_sub,one_mul]

theorem centre [D.Slim] {x} (many : 1<Fintype.card (D.Block x)) (r : D.Reflection x)
    {g u} (t : D.slope g u) : ∃ h : GroupOf G, h.val x=x ∧ D.slope h u := by
  let i := D.f x-D.f (g.val x)
  let a := D.T i*g
  have v : D.f x=D.f (a.val x) := by
    change D.f x=D.f ((D.T i).val (g.val x))
    rw [D.raise];simp [i]
  obtain ⟨k,n,b⟩ := D.sym (D.one_level many r (D.colour a x).symm v)
  refine ⟨k*a,b,?_⟩
  have w := D.combine (D.k_slope n) (D.combine (D.t_slope i) t)
  simpa only [one_mul] using w

theorem all_levels [D.Slim] {x y z} (many : 1<Fintype.card (D.Block x)) (r : D.Reflection x)
    (cy : D.C.c x=D.C.c y) (cz : D.C.c x=D.C.c z)
    (l : D.f y=D.f z) : D.B y z := by
  let a := D.f x-D.f z
  apply (D.passes (D.T a) y z).mpr
  have h : D.B x ((D.T a).val y) := D.one_level many r (by rw [D.colour,cy])
    (by rw [D.raise,l];simp [a])
  exact D.trans (D.sym h) (D.one_level many r (by rw [D.colour,cz])
    (by rw [D.raise];simp [a]))

theorem opposite [D.Slim] {x y z} (many : 1<Fintype.card (D.Block x)) (r : D.Reflection x)
    (cy : D.C.c x=D.C.c y) (cz : D.C.c x=D.C.c z)
    {g : GroupOf G} (a : g.val x=z) (b : g.val y=x) :
    ∃ j : GroupOf G, j.val x=x ∧ D.B (j.val y) z := by
  obtain ⟨u,_,s⟩ := D.slopes g
  obtain ⟨h,v,t⟩ := D.centre many r s
  obtain ⟨l,e,w⟩ := r
  have q := D.combine t w
  have d : (h*l).val x=x := (congrArg h.val e).trans v
  have k := s x y
  rw [a,b] at k
  have m := q x y
  rw [d,mul_neg_one,neg_mul,←k,neg_sub] at m
  exact ⟨h*l,d,D.all_levels many ⟨l,e,w⟩ (by rw [D.colour,cy]) cz (sub_left_inj.mp m)⟩

end NutPrime.Deck
end
end

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

def inner (x y) := D.C.c x=D.C.c y ∧ G.Adj x y

theorem at_x {x y z} (a : D.inner x y) (b : D.inner x z) :
    ∃ g : GroupOf G, (g.val x=x ∧ g.val y=z) ∨ (g.val x=z ∧ g.val y=x) := by
  obtain ⟨g,e⟩ := D.three a.2 b.2 rfl (a.1.symm.trans b.1)
  exact ⟨elem g,e⟩

theorem no_reversal [D.Slim] {x} (r : ¬D.Reflection x) {g : GroupOf G}
    (a : g.val x=x) (y : W) : D.Q x (g.val y)=D.Q x y := by
  obtain ⟨u,n,s⟩ := D.slopes g
  rcases D.at_sign u n s with h|h
  · exact D.odd_fix a s h y
  have t := D.power s (half p)
  rw [h] at t
  exact (r ⟨_,pow_fix a _,t⟩).elim

theorem two_targets [D.Slim] {x y} (many : 1<Fintype.card (D.Block x)) (a : D.inner x y) :
    ∃ w, D.inner x w ∧ ∀ z, D.inner x z → D.Q x z=D.Q x y ∨ D.Q x z=D.Q x w := by
  by_cases r : D.Reflection x
  · obtain ⟨l,f,t⟩ := r
    let w := l.val.symm y
    have m : D.inner x w := by
      constructor
      · exact a.1.trans (D.colour l⁻¹ y).symm
      apply (l.property _ _).mp
      rw [f,show l.val w=y from l.val.apply_symm_apply _]
      exact a.2
    refine ⟨w,m,fun z i => ?_⟩
    have send : ∃ g : GroupOf G, g.val x=x ∧ D.B (g.val y) z := by
      obtain ⟨g,e⟩ := D.at_x a i
      rcases e with ⟨e,d⟩|⟨e,d⟩
      · exact ⟨g,e,by rw [d]; exact D.self _⟩
      exact D.opposite many ⟨l,f,t⟩ a.1 i.1 e d
    obtain ⟨g,h,b⟩ := send
    rw [← D.q_fix b]
    obtain ⟨u,n,s⟩ := D.slopes g
    rcases D.at_sign u n s with odd|even
    · exact .inl (D.odd_fix h s odd y)
    have d : (g*l).val x=x := (congrArg g.val f).trans h
    have p' : (u*(-1))^half p=1 := by
      rw [mul_pow,even,D.half_odd.neg_pow,one_pow,neg_one_mul,neg_neg]
    have e := D.odd_fix d (D.combine s t) p' w
    rw [show (g*l).val w=g.val y from congrArg g.val (l.val.apply_symm_apply y)] at e
    exact .inr e
  obtain ⟨k,t⟩ := D.move a.1.symm
  have s : D.inner x (k.val x) := by
    refine ⟨(D.colour k x).symm,?_⟩
    have m := (k.property _ _).mpr a.2
    rw [t] at m
    exact m.symm
  refine ⟨k.val x,s,fun z i => ?_⟩
  obtain ⟨g,e⟩ := D.at_x a i
  rcases e with ⟨e,d⟩|⟨e,d⟩
  · exact .inl (d ▸ D.no_reversal r e y)
  have m : (g*k⁻¹).val x=x := by
    change g.val (k.val.symm x)=x
    rw [show k.val.symm x=y from k.val.symm_apply_eq.mpr t.symm,d]
  have h := D.no_reversal r m (k.val x)
  rw [show (g*k⁻¹).val (k.val x)=z from (congrArg g.val (k.val.symm_apply_apply x)).trans e] at h
  exact .inr h

end NutPrime.Deck
end
end
