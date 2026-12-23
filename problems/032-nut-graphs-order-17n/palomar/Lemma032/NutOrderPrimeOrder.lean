module

public import Lemma032.NutOrderHarmonicChart
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

section
noncomputable section
open Nut19 NutBlocks NutDensity Finset Classical
namespace NutPrime
variable {W I : Type} [Fintype W] {G : SimpleGraph W} {p s : ℕ}

structure Levels (C : Colours G) (f : W → ZMod p) (m : Fin 2 → ℕ) : Prop where
  affine : Affine G f
  size : ∀ i, Fintype.card (C.Part i)=m i*p
  positive : ∀ i, 0 < m i
  flat : ∀ (i : Fin 2) (z : ZMod p), count (fun x : C.Part i => f x.val=z)=m i

variable [Fact p.Prime] {f : W → ZMod p} {T : Rails G I p} {C : Colours G} {m : Fin 2 → ℕ}

theorem get_levels (a : T.linearAlong f 1) (h : Affine G f) (C : Colours G) :
    ∃ m, Levels C f m := by
  let m := fun i => count (fun x : C.Part i => f x.val=0)
  have level (i : Fin 2) (z : ZMod p) :
      count (fun x : C.Part i => f x.val=z)=m i := by
    apply count.relabel (C.perm i (T.shift (-z)))
    intro x
    change f (T.shift (-z) x.val)=0 ↔ f x.val=z
    rw [a,mul_one,← sub_eq_add_neg,sub_eq_zero]
  have eq (i : Fin 2) : Fintype.card (C.Part i) = m i*p := by
    have e := count.constant (fun x : C.Part i => fun z : ZMod p => f x.val=z)
      (d:=1) (fun x => card_eq_one.mpr ⟨f x.val,by ext z; simp [eq_comm]⟩) (level i)
    rwa [mul_one,ZMod.card,mul_comm] at e
  refine ⟨m,h,eq,fun i => ?_,level⟩
  have t := Fintype.card_pos_iff.mpr (C.full i)
  rw [eq] at t
  exact Nat.pos_of_mul_pos_right t

namespace Levels
variable (a : Levels C f m)

include a in
theorem total (n : Fintype.card W=s*p) : m 0 + m 1=s := by
  have t := C.card 0 1 (by decide)
  rw [a.size,a.size,← add_mul,n] at t
  exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos t

include a in
theorem times (n : Fintype.card W=s*p) (r : s.Prime) :
    Nat.Coprime (m 0) (m 1) := by
  have g : (m 0).gcd (m 1) ∣ s :=
    (a.total n) ▸ Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  apply (r.eq_one_or_self_of_dvd _ g).resolve_right
  intro eq
  have t := Nat.le_of_dvd (a.positive 0) (Nat.gcd_dvd_left (m 0) (m 1))
  have := a.total n
  have := a.positive 1
  omega

include a in
theorem regular (n : Fintype.card W=s*p) (r : s.Prime)
    (o : Odd (Fintype.card W)) (nut : IsNut G) {d} (reg : regularDegree G d)
    (pos : 0<d) :
    ∃ c : ℕ, 0<c ∧ Even c ∧ d=s*c ∧ ∀ (i : Fin 2) x, C.into i x=m i*c := by
  obtain ⟨w⟩ := nut.1
  have h (i : Fin 2) (x : W) : C.into i x = C.into i w := by
    have e := C.common o nut reg pos x w
    fin_cases i
    · exact e
    have b := C.valence reg x
    have z := C.valence reg w
    change C.into 1 x=C.into 1 w
    omega
  have t (i) : s*C.into i w = m i*d := by
    have eq := (C.part_count o reg pos (h i)).2.2
    rw [n,a.size,mul_comm s,mul_comm (m i),mul_assoc,mul_assoc] at eq
    exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos eq
  obtain ⟨c,eq⟩ : s∣d := by
    apply (r.dvd_mul.mp (show s ∣ m 0*d from ⟨_,(t 0).symm⟩)).resolve_left
    intro e
    have := Nat.le_of_dvd (a.positive _) e
    have := a.positive 1
    have := a.total n
    omega
  have odd := (Nat.odd_mul.mp (show Odd (s*p) from n ▸ o)).1
  have even := degree_even o reg
  rw [eq] at pos even
  refine ⟨c,Nat.pos_of_mul_pos_left pos,
    (Nat.even_mul.mp even).resolve_left (Nat.not_even_iff_odd.mpr odd),eq,fun i x => ?_⟩
  rw [h]
  apply Nat.eq_of_mul_eq_mul_left r.pos
  rw [t,eq,mul_left_comm]

end Levels
end NutPrime
end
end

section
/-! The product of all internal directed differences on each side bounds
the possible slopes without assuming a cyclic automorphism group. -/
noncomputable section
open Nut19 NutBlocks NutDensity Finset Classical
namespace NutPrime.Levels
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p c : ℕ} [Fact p.Prime]
variable {C : Colours G} {f : W → ZMod p} {m : Fin 2 → ℕ}
variable (a : Levels C f m) (q : Three C)
variable (deg : ∀ i x, C.into i x=m i*c)

theorem enlarge {X : Type} [Fintype X] {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    count P ≤ count Q :=
  card_le_card (fun x t => mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp t).2⟩)

theorem agree {X : Type} [Fintype X] {P Q : X → Prop} (h : ∀ x, P x → Q x)
    (k : count Q ≤ count P) (x : X) : Q x → P x := by
  have g : univ.filter P = univ.filter Q := eq_of_subset_of_card_le
    (fun y t => mem_filter.mpr ⟨mem_univ _,h y (mem_filter.mp t).2⟩) k
  simpa using (show x∈univ.filter Q → x∈univ.filter P from fun t => g.symm ▸ t)

theorem count_filter {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] :
    count P = (univ.filter P).card := by
  unfold count
  congr 2

include a q deg in
theorem distinct (i : Fin 2) (two : 1<c) {x y : C.Part i} (h : G.Adj x.val y.val) :
    f y.val - f x.val ≠ 0 := by
  intro e
  have r := sub_eq_zero.mp e
  have z : C.into i x.val ≤ count (fun t : C.Part i => f t.val=f x.val) := by
    apply enlarge
    intro t w
    obtain ⟨g,u⟩ := q h w rfl (y.property.trans t.property.symm)
    obtain ⟨k,b,_,d⟩ := a.affine g
    have s : f (g y.val)=f (g x.val) := by simp only [d,r]
    rcases u with ⟨l,o⟩|⟨l,o⟩
    · rwa [l,o] at s
    rw [l,o] at s
    exact s.symm
  rw [deg,a.flat] at z
  exact (lt_mul_of_one_lt_right (a.positive i) two).not_ge z

include a q deg in
theorem product_order (i : Fin 2) (two : 1<c)
    (g : G ≃g G) (u b : ZMod p) (l : ∀ x, f (g x)=u*f x+b) :
    (u^c)^(m i^2)=1 := by
  let E := univ.filter (fun x : C.Part i × C.Part i => G.Adj x.1.val x.2.val)
  let Δ (x : C.Part i × C.Part i) := f x.2.val-f x.1.val
  have card : E.card = c * (m i)^2 * p := by
    change count _ = _
    rw [count.sum,Fintype.sum_prod_type]
    have line (v : C.Part i) :
        (∑ y : C.Part i, if G.Adj v.val y.val then 1 else 0) = m i*c :=
      (count.sum _).symm.trans (deg i _)
    simp only [line,sum_const,card_univ,smul_eq_mul,a.size]
    ring
  have nz : (∏ x∈E, Δ x) ≠ 0 := prod_ne_zero_iff.mpr fun x h =>
    a.distinct q deg i two (mem_filter.mp h).2
  have eq : (∏ x∈E, u*Δ x) = ∏ x∈E, Δ x := by
    apply Finset.prod_equiv ((C.perm i g).prodCongr (C.perm i g))
    · intro x
      simp only [E,mem_filter,mem_univ,true_and]
      exact g.map_rel_iff.symm
    intro x _
    change u*(f x.2.val-f x.1.val)=f (g x.2.val)-f (g x.1.val)
    rw [l,l,add_sub_add_right_eq_sub,mul_sub]
  rw [prod_mul_distrib,prod_const,card,pow_mul,ZMod.pow_card,pow_mul] at eq
  exact mul_right_cancel₀ nz (eq.trans (one_mul _).symm)

include a q deg in
theorem order (co : Nat.Coprime (m 0) (m 1)) (two : 1<c)
    (g : G ≃g G) (u b : ZMod p) (l : ∀ x, f (g x)=u*f x+b) : u^c=1 := by
  have ord (i) := orderOf_dvd_iff_pow_eq_one.mpr (a.product_order q deg i two g u b l)
  have e : (m 0^2).gcd (m 1^2)=1 := (co.pow_left 2).pow_right 2
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
    (e ▸ Nat.dvd_gcd (ord 0) (ord 1)))

end NutPrime.Levels
end
end

section
/-! Saturation of the neighbour sets and the physical contradiction. -/
noncomputable section
open Nut19 NutBlocks NutDensity Finset Classical Polynomial
namespace NutPrime.Levels
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p c s d : ℕ} [Fact p.Prime]
variable {C : Colours G} {f : W → ZMod p} {m : Fin 2 → ℕ}
variable (a : Levels C f m) (q : Three C)
variable (deg : ∀ i x, C.into i x=m i*c)

include a in
theorem capacity (i : Fin 2) (z : ZMod p) (S : Finset (ZMod p)) :
    count (fun t : C.Part i => f t.val-z ∈ S) = S.card*m i := by
  rw [count_filter,←sum_card_fiberwise_eq_card_filter]
  have level (u : ZMod p) :
      (univ.filter (fun t : C.Part i => f t.val-z=u)).card = m i := by
    rw [←count_filter]
    refine Eq.trans ?_ (a.flat i (u+z))
    apply count.relabel (Equiv.refl _)
    intro t
    exact sub_eq_iff_eq_add.symm
  simp only [level,sum_const,smul_eq_mul]

include a q deg in
theorem saturated (co : Nat.Coprime (m 0) (m 1)) (two : 1<c) (ev : Even c)
    {x y x' : W} (h : G.Adj x y) (cx : C.c x=C.c x') (fx : f x = f x') :
    G.Adj x' y := by
  let S := nthRootsFinset c ((f y-f x)^c)
  have incl (z : C.Part (C.c y)) (e : G.Adj x' z.val) : f z.val-f x'∈S := by
    obtain ⟨g,t⟩ := q h e cx z.property.symm
    obtain ⟨u,b,_,l⟩ := a.affine g
    have k : (f (g y)-f (g x))^c = (f y-f x)^c := by
      rw [l,l,add_sub_add_right_eq_sub,←mul_sub,mul_pow,a.order q deg co two g u b l,one_mul]
    apply (mem_nthRootsFinset (by omega : 0<c) _).mpr
    rcases t with ⟨d,w⟩|⟨d,w⟩
    · rwa [d,w] at k
    rw [d,w,← neg_sub (f z.val) (f x'),ev.neg_pow] at k
    exact k
  have le : S.card≤c := by
    unfold S
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots ..)
  have bound : count (fun z : C.Part (C.c y) => f z.val-f x'∈S) ≤ C.into (C.c y) x' := by
    rw [a.capacity,deg,mul_comm]
    exact Nat.mul_le_mul_left _ le
  apply agree incl bound ⟨y,rfl⟩
  rw [←fx]
  exact (mem_nthRootsFinset (by omega : 0<c) _).mpr rfl

include a in
theorem collision (n : Fintype.card W=s*p) (r : s.Prime) (o : Odd (Fintype.card W))
    (nut : IsNut G) (reg : regularDegree G d) (ed : HasEdgeOrbits G 3) : False := by
  have pos := degree_pos reg ed
  obtain ⟨k,kp,ke,_,e⟩ := a.regular n r o nut reg pos
  have k2 : 1<k := by have := Nat.even_iff.mp ke;omega
  have os := Nat.odd_iff.mp (Nat.odd_mul.mp (show Odd (s*p) from n ▸ o)).1
  have lt : Fintype.card (Fin 2 × ZMod p) < Fintype.card W := by
    rw [Fintype.card_prod,Fintype.card_fin,ZMod.card,n]
    exact Nat.mul_lt_mul_of_pos_right (by have := r.one_lt;omega) (Fact.out : p.Prime).pos
  obtain ⟨x,y,ne,t⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v => (C.c v,f v)) lt
  obtain ⟨cx,fx⟩ := Prod.mk.inj t
  obtain ⟨z,j⟩ := C.onto (1-C.c x)
  have zx : C.c z≠C.c x := by
    rw [j]
    generalize C.c x=i
    fin_cases i <;> decide
  have u : Three C := three C o nut ed
  have co := a.times n r
  exact Colours.pair_distinct nut ne (fun h => zx (congrArg C.c h))
    (fun h => zx ((congrArg C.c h).trans cx.symm)) fun w =>
      ⟨fun h => a.saturated u e co k2 ke h cx fx,fun h => a.saturated u e co k2 ke h cx.symm fx.symm⟩

end NutPrime.Levels
end
end

section
/-! Regular graphs of order sp at bounded degree, for primes s and p. -/
open Nut19 NutDensity
namespace NutPrime

theorem poly_thin {s p d D : ℕ} (r : s.Prime) (o : Odd s) (b : p.Prime) (l : Odd p)
    (big : 2 * (2*D+1)^s<p) (le : d≤D) : ¬ regularOrder (s*p) d := by
  intro v
  let : Fact p.Prime := ⟨b⟩
  obtain ⟨W,fin,n,G,nut,⟨t,h,k⟩,ed,reg⟩ := v
  let C : Colours G := ⟨t,h,k⟩
  have m : within G D := fun x => (reg x).trans_le le
  have odd : Odd (Fintype.card W) := by rw [n];exact o.mul l
  obtain ⟨I,fI,T,f,_,a,q⟩ := poly_quotient C n odd nut m ((degree_pos reg ed).trans_le le) big
  obtain ⟨z,c⟩ := get_levels a q C
  exact c.collision n r odd nut reg ed

theorem poly_unbounded {s : ℕ} (r : s.Prime) (o : Odd s) (D B : ℕ) :
    ∃ p, p.Prime ∧ Odd p ∧ s < p ∧ B < p ∧
      ∀ d, d≤D → ¬ regularOrder (s*p) d := by
  obtain ⟨p,g,b⟩ := Nat.exists_infinite_primes (2 * (2*D+1)^s + s + B + 3)
  have h : Odd p := b.odd_of_ne_two (by omega)
  exact ⟨p,b,h,by omega,by omega,fun _ e => poly_thin r o b h (by omega) e⟩

theorem poly_at_seventeen (D B : ℕ) :
    ∃ p, p.Prime ∧ Odd p ∧ 17 < p ∧ B < p ∧
      ∀ d, d≤D → ¬ regularOrder (17*p) d :=
  poly_unbounded (by decide) (by decide) D B

end NutPrime
end
