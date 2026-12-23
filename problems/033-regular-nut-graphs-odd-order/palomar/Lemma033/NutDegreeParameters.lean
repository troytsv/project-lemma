module

public import Lemma033.NutDegreeLifts

@[expose] public section

/-! Testing the individual members of both families. -/

noncomputable section
open NutInc Nut19 Finset Classical
namespace NutDensity.Lift
variable {q r w x B t p : ℕ} [NeZero q] [NeZero r] [NeZero w]

omit [NeZero q] [NeZero r] [NeZero w] in
private theorem scalar (π : ZMod r →+* ZMod p) (u : ZMod p → ℝ)
    (ht : π t = 1 ∨ π t = -1) (S : Finset (ZMod q)) (T : Finset (ZMod w)) (v : Index q r w) :
    act S T t (fun j => u (π j.2.1)) v =
    S.card * (T.card * (u (π v.2.1+1) + u (π v.2.1-1))) := by
  rw [act]
  simp only [moves,Prod.fst_add,Prod.fst_sub,map_add,map_sub,sum_const,nsmul_eq_mul]
  rcases ht with h|h
  · rw [h]
  rw [h,sub_neg_eq_add,← sub_eq_add_neg,add_comm (u (_-1))]

variable (F : Frame q x) (C : Cosets w B) (P : Slopes r) [Fact q.Prime]
theorem bad_vector (d : p ∣ r) (a : echo p P.t) (b : echo p P.b) (u : ZMod p → ℝ) :
    InAdjKernel (graph F C P)
      (stack (fun j => u (ZMod.castHom d (ZMod p) j.2.1))
        (fun j => -(x:ℝ) * u (ZMod.castHom d (ZMod p) j.2.1))) := by
  let π := ZMod.castHom d (ZMod p)
  have h (t : ℕ) (ht : 0 < t) (e : echo p t) : π t = 1 ∨ π t = -1 := by
    rw [map_natCast]
    exact echo_mod ht e
  have ea := h _ P.ht.1 a
  have eb := h _ P.hb.1 b
  have eo : π (↑(1:ℕ)) = 1 ∨ π (↑(1:ℕ)) = -1 := Or.inl (by simp)
  let y := fun i => -(x:ℝ)*u i
  let f := fun j : Index q r w => u (π j.2.1)
  let g := fun j : Index q r w => y (π j.2.1)
  rintro (⟨v,i⟩|⟨v,⟨⟩⟩)
  · change row (graph F C P).Adj (stack f g) (L v i) = 0
    rw [left_row]
    change act F.S C.U P.t f v + act {0} C.V P.b g v = 0
    unfold f g
    rw [scalar π u ea,scalar π y eb,F.size,C.size,C.sizeV,card_singleton]
    unfold y
    push_cast
    ring
  · change row (graph F C P).Adj (stack f g) (R v) = 0
    rw [stack_right]
    unfold f g
    rw [scalar π y eo,scalar π u eb,C.size,C.sizeV,card_singleton]
    unfold y
    push_cast
    ring

theorem safe_of_nut (pos : 0 < x) (h : IsNut (graph F C P)) : safe r P.t P.b := by
  intro p hp d a b
  let : Fact p.Prime := ⟨hp⟩
  let i : Fin x := ⟨0,pos⟩
  let u := fun j : ZMod p => if j=0 then (1:ℝ) else 0
  obtain ⟨_,z,nz,span⟩ := h
  obtain ⟨c,e⟩ := (span _).mp (bad_vector F C P d a b u)
  have h₀ := e (L (0,0,0) i)
  have h₁ := e (L (0,1,0) i)
  simp only [L,stack,map_zero,map_one,u,ite_true,one_ne_zero,ite_false] at h₀ h₁
  have step := (mul_eq_zero.mp h₁.symm).resolve_right (nz _)
  rw [step,zero_mul] at h₀
  exact one_ne_zero h₀

theorem exact_test [Fact w.Prime] (D : Bounds q r w x B) :
    IsNut (graph F C P) ↔ safe r P.t P.b :=
  ⟨safe_of_nut F C P (by have := D.labels; omega),nut F C P D⟩

end NutDensity.Lift

namespace NutDensity
def half (r : ℕ) := Ioc 0 (r/2)
def choices (r : ℕ) :=
  ((half r) ×ˢ (half r)).filter fun z => safe r z.1 z.2

theorem half_mem {r t : ℕ} (o : Odd r) : t ∈ half r ↔ small r t := by
  rw [half,mem_Ioc,small]
  have := Nat.odd_iff.mp o
  omega
end NutDensity

/-! An exact count, allowing prime powers in the cyclic coordinate. -/

namespace NutDensity.Param
variable {p r : ℕ}

abbrev Plane (r : ℕ) := ZMod r × ZMod r
private def pm (x : ZMod p) := x=1 ∨ x= -1
private def avoid (v : Plane p) := ¬ (pm v.1 ∧ pm v.2)

private def reduce (r p : ℕ) : Plane r →+ Plane p :=
  if h : p ∣ r then
    let f := (ZMod.castHom h (ZMod p)).toAddMonoidHom
    (f.comp (AddMonoidHom.fst ..)).prod (f.comp (AddMonoidHom.snd ..))
  else 0

private theorem reduce_apply (d : p ∣ r) (v : Plane r) :
    reduce r p v = (ZMod.castHom d (ZMod p) v.1,ZMod.castHom d (ZMod p) v.2) := by
  rw [reduce,dite_eq_left d]; rfl

private def sieve (r : ℕ) [NeZero r] (S : Finset ℕ) : Finset (Plane r) :=
  univ.filter fun z => ∀ p ∈ S, avoid (reduce r p z)

private theorem sieve_iff [NeZero r] (S : Finset ℕ) (z : Plane r) :
    z ∈ sieve r S ↔ ∀ p ∈ S, avoid (reduce r p z) := by
  simp [sieve]

private def localSet (p : ℕ) [NeZero p] := (univ : Finset (Plane p)).filter avoid

private theorem local_card [Fact p.Prime] (o : Odd p) : (localSet p).card=p^2-4 := by
  have l := (Fact.out : p.Prime).two_le
  have := Nat.odd_iff.mp o
  have h : small p 1 := ⟨by decide,by omega⟩
  have nz : (1:ZMod p) ≠ -1 := by simpa using h.anti
  let T : Finset (ZMod p) := {1,-1}
  have n : T.card = 2 := by simp [T,nz]
  have e : localSet p = univ \ (T ×ˢ T) := by
    ext v
    simp [localSet,avoid,pm,T]
  rw [e,card_sdiff_of_subset (subset_univ _),card_product,n,card_univ,Fintype.card_prod,
      ZMod.card,sq]

private theorem section_exists [NeZero r] [Fact p.Prime] (d : p ∣ r)
    (S : Finset ℕ) (sub : S ⊆ r.primeFactors) (ne : p ∉ S) :
    ∃ f : Plane p → Plane r, (∀ y, reduce r p (f y)=y) ∧
      ∀ q ∈ S, ∀ y, reduce r q (f y)=0 := by
  let A := ∏ q ∈ S, q
  have good : p.Coprime A := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (Fact.out : p.Prime) (Nat.mem_primeFactors.mp (sub hq)).1).mpr
      (by rintro rfl; contradiction)
  have nz : (A:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mp good)
  let u := fun a : ZMod p => (A:ZMod r) * (((a/(A:ZMod p)).val:ℕ):ZMod r)
  refine ⟨fun y => (u y.1,u y.2),fun y => ?_,fun q hq y => ?_⟩
  · rw [reduce_apply d]
    simp only [u,map_mul,map_natCast,ZMod.natCast_zmod_val,mul_div_cancel₀ _ nz,Prod.mk.eta]
  · have v : q ∣ A := dvd_prod_of_mem id hq
    rw [reduce_apply (Nat.mem_primeFactors.mp (sub hq)).2.1]
    simp only [u,map_mul,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr v,zero_mul]
    rfl

private theorem sieve_step [NeZero r] [Fact p.Prime] (o : Odd p) (d : p ∣ r)
    (S : Finset ℕ) (sub : S ⊆ r.primeFactors) (ne : p ∉ S) :
    (sieve r (insert p S)).card * p^2 = (sieve r S).card * (p^2-4) := by
  obtain ⟨f,h,u⟩ := section_exists d S sub ne
  let T : Plane r × Plane p → Plane r × Plane p :=
    fun z => (z.1 + f z.2 - f (reduce r p z.1), reduce r p z.1)
  have hp (z) : reduce r p (T z).1 = z.2 := by
    simp [T,h]
  have toggle (z) : T (T z)=z := by
    change ((T z).1 + f (T z).2 - f (reduce r p (T z).1),reduce r p (T z).1)=z
    rw [hp]
    simp [T]
  have old (z) : (T z).1 ∈ sieve r S ↔ z.1 ∈ sieve r S := by
    rw [sieve_iff,sieve_iff]
    refine forall_congr' fun q => forall_congr' fun hq => ?_
    simp only [T,map_sub,map_add,u q hq,sub_zero,add_zero]
  let X := sieve r (insert p S) ×ˢ (univ : Finset (Plane p))
  let Y := sieve r S ×ˢ localSet p
  have mem (z) : T z ∈ X ↔ z ∈ Y := by
    simp only [X,Y,localSet,mem_product,mem_univ,and_true,mem_filter,true_and]
    rw [sieve_iff,forall_mem_insert,hp,←sieve_iff,old,and_comm]
  have e : X.card=Y.card := by
    refine card_bij' (fun z _ => T z) (fun z _ => T z) ?_
      (fun z h => (mem z).mpr h) (fun z _ => toggle z) (fun z _ => toggle z)
    intro z hz
    exact (mem (T z)).mp (by rwa [toggle])
  simpa only [X,Y,card_product,card_univ,Fintype.card_prod,ZMod.card,sq,local_card o] using e

private theorem sieve_count [NeZero r] (o : Odd r) {S : Finset ℕ} (sub : S ⊆ r.primeFactors) :
    ((sieve r S).card : ℝ) = (r:ℝ)^2 * ∏ p ∈ S, (1 - 4 / (p:ℝ)^2) := by
  induction S using Finset.induction_on with
  | empty => simp [sieve,Plane,ZMod.card,sq]
  | @insert p S ne ih =>
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp (sub (mem_insert_self ..))
    let : Fact p.Prime := ⟨pr⟩
    have hp : (0:ℝ)<p := by exact_mod_cast pr.pos
    have four : 4≤p^2 := by nlinarith [pr.two_le]
    have u : S ⊆ r.primeFactors := (subset_insert ..).trans sub
    have e := congrArg (Nat.cast : ℕ → ℝ) (sieve_step (o.of_dvd_nat d) d S u ne)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub four,Nat.cast_pow,ih u] at e
    rw [prod_insert ne]
    apply mul_right_cancel₀ (pow_ne_zero 2 hp.ne')
    rw [e]
    push_cast
    field_simp

private def put (r : ℕ) (t : ℕ) (s : Bool) : ZMod r := if s then -t else t

private theorem pm_put {t : ℕ} (l : 0<t) (s : Bool) :
    pm (put p t s) ↔ echo p t := by
  have e : pm (t:ZMod p) ↔ echo p t := by
    refine ⟨?_,echo_mod l⟩
    rintro (a|a)
    · left
      rw [← ZMod.natCast_eq_zero_iff _ p,Nat.cast_sub l,a,Nat.cast_one,sub_self]
    right
    rw [← ZMod.natCast_eq_zero_iff _ p,Nat.cast_add,a,Nat.cast_one,neg_add_cancel]
  cases s
  · exact e
  change pm (-(t:ZMod p)) ↔ echo p t
  rw [←e,pm,pm,neg_inj,neg_eq_iff_eq_neg,or_comm]

private theorem put_ne {t : ℕ} (a : small r t) (s : Bool) : put r t s ≠ 0 := by
  cases s <;> simp [put,a.ne]

private theorem put_onto [NeZero r] (o : Odd r) {v : ZMod r} (nz : v ≠ 0) :
    ∃ t s, small r t ∧ put r t s = v := by
  have a := ZMod.val_lt v
  have b := ZMod.val_pos.mpr nz
  have := Nat.odd_iff.mp o
  by_cases l : 2*v.val<r
  · exact ⟨v.val,false,⟨b,l⟩,ZMod.natCast_zmod_val _⟩
  refine ⟨(-v).val,true,?_,?_⟩
  · rw [small,ZMod.neg_val,ite_eq_right nz]; omega
  · change -(((-v).val:ℕ):ZMod r)=v
    rw [ZMod.natCast_zmod_val,neg_neg]

private theorem put_inj [NeZero r] {t b : ℕ} {s u : Bool} (ht : small r t) (hb : small r b)
    (e : put r t s=put r b u) : t=b ∧ s=u := by
  have eq : t=b := by
    apply ht.unique hb
    cases s <;> cases u <;> simp [put,neg_eq_iff_eq_neg] at e <;> tauto
  subst b
  refine ⟨rfl,?_⟩
  cases s <;> cases u <;> first | rfl | simp [put,ht.anti,Ne.symm ht.anti] at e

private def signedPair (r : ℕ) (u : (ℕ × ℕ) × (Bool × Bool)) : Plane r :=
  (put r u.1.1 u.2.1,put r u.1.2 u.2.2)

private theorem signed_iff [NeZero r] {t b : ℕ} (ht : small r t) (hb : small r b)
    (s u : Bool) :
    signedPair r ((t,b),(s,u)) ∈ sieve r r.primeFactors ↔ safe r t b := by
  rw [sieve_iff]
  have g {p : ℕ} (d : p∣r) :
      avoid (reduce r p (signedPair r ((t,b),(s,u)))) ↔ ¬ (echo p t ∧ echo p b) := by
    rw [reduce_apply d,← pm_put (p:=p) ht.1 s,← pm_put (p:=p) hb.1 u]
    have e (n s) : ZMod.castHom d (ZMod p) (put r n s) = put p n s := by
      cases s <;> simp only [put,Bool.false_eq_true,ite_false,ite_true,map_neg,map_natCast]
    simp only [avoid,signedPair,e]
  constructor
  · intro e p hp d a z
    exact (g d).mp (e p (Nat.mem_primeFactors.mpr ⟨hp,d,NeZero.ne _⟩)) ⟨a,z⟩
  intro e p h
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp h
  exact (g d).mpr (fun b => e p hp d b.1 b.2)

private def axes (z : Plane r) := z.1=0 ∨ z.2=0

private theorem interior_card [NeZero r] (o : Odd r) :
    ((sieve r r.primeFactors).filter fun z => ¬ axes z).card = (choices r).card*4 := by
  let signs := (univ : Finset (Bool × Bool))
  have four : signs.card = 4 := by simp [signs]
  rw [←four,←card_product]
  symm
  refine card_bij (fun z _ => signedPair r z) ?_ ?_ ?_
  · rintro ⟨⟨t,b⟩,s,u⟩ h
    obtain ⟨ht,hb,g⟩ : small r t ∧ small r b ∧ safe r t b := by
      simpa [signs,choices,half_mem o,and_assoc] using h
    exact mem_filter.mpr ⟨(signed_iff ht hb s u).mpr g,
      not_or.mpr ⟨put_ne ht s,put_ne hb u⟩⟩
  · rintro ⟨⟨t,b⟩,s,u⟩ h ⟨⟨t',b'⟩,s',u'⟩ h' e
    simp only [mem_product,choices,mem_filter,half_mem o] at h h'
    obtain ⟨rfl,rfl⟩ := put_inj (s:=s) (u:=s') h.1.1.1 h'.1.1.1 (congrArg Prod.fst e)
    obtain ⟨rfl,rfl⟩ := put_inj (s:=u) (u:=u') h.1.1.2 h'.1.1.2 (congrArg Prod.snd e)
    rfl
  rintro ⟨x,y⟩ h
  obtain ⟨v,a⟩ := mem_filter.mp h
  obtain ⟨t,s,ht,rfl⟩ := put_onto o (not_or.mp a).1
  obtain ⟨b,u,hb,rfl⟩ := put_onto o (not_or.mp a).2
  refine ⟨((t,b),(s,u)),?_,rfl⟩
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨(half_mem o).mpr ht,(half_mem o).mpr hb⟩,(signed_iff ht hb s u).mp v⟩,mem_univ _⟩

private theorem axes_card [NeZero r] :
    ((sieve r r.primeFactors).filter axes).card + 1=2*r := by
  let A : Finset (Plane r) := {0} ×ˢ univ
  let B : Finset (Plane r) := univ ×ˢ {0}
  have e : (sieve r r.primeFactors).filter axes = A ∪ B := by
    ext v
    simp only [mem_filter,A,B,mem_union,mem_product,mem_singleton,mem_univ,
      and_true,true_and,axes,and_iff_right_iff_imp]
    intro h
    rw [sieve_iff]
    intro p hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    let : Fact p.Prime := ⟨pr⟩
    rw [reduce_apply d]
    rcases h with h|h <;> simp only [avoid,pm,h,map_zero] <;> simp
  have f : A ∩ B = {0} := by
    ext v
    simp [A,B,Prod.ext_iff,eq_comm]
  have g := card_union_add_card_inter A B
  rw [e]
  rw [f,card_singleton] at g
  rw [g]
  simp [A,B,ZMod.card,two_mul]

end NutDensity.Param
namespace NutDensity
open Param

def countFormula (r : ℕ) : ℝ :=
  ((r:ℝ)^2 * (∏ p ∈ r.primeFactors, (1 - 4 / (p:ℝ)^2)) - 2*r + 1) / 4

theorem exact_choices (r : ℕ) (o : Odd r) : ((choices r).card : ℝ) = countFormula r := by
  let : NeZero r := ⟨o.pos.ne'⟩
  have s := sieve_count o (S:=r.primeFactors) (by rfl)
  have z := card_filter_add_card_filter_not (s:=sieve r r.primeFactors) axes
  rw [interior_card o] at z
  have n : (sieve r r.primeFactors).card + 1=2*r + (choices r).card*4 := by
    have := axes_card (r:=r)
    omega
  have e := congrArg (Nat.cast : ℕ → ℝ) n
  push_cast at e
  unfold countFormula
  rw [←s]
  linarith

private def factor (n : ℕ) : ℝ := 1-4 / (n:ℝ)^2
private def oddTerm (i : ℕ) := 2*i+3

private theorem telescope (m : ℕ) :
    (∏ p ∈ (range m).image oddTerm, factor p) = (2*(m:ℝ)+3) / (3*(2*m+1)) := by
  rw [prod_image (by intro i _ j _; simp [oddTerm])]
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [prod_range_succ,ih,factor,oddTerm]
    push_cast
    field_simp
    ring

theorem lower_choices (r : ℕ) (o : Odd r) :
    ((r:ℝ)-1)*(r-3)/12 ≤ ((choices r).card:ℝ) := by
  obtain ⟨m,rfl⟩ := o
  have h : (2*m+1).primeFactors ⊆ (range m).image oddTerm := by
    intro p hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have e := Nat.odd_iff.mp ((show Odd (2*m+1) from ⟨m,rfl⟩).of_dvd_nat d)
    have := Nat.le_of_dvd (by omega : 0<2*m+1) d
    have := pr.two_le
    exact mem_image.mpr ⟨p/2-1,mem_range.mpr (by omega),by unfold oddTerm; omega⟩
  have g : (∏ p ∈ (range m).image oddTerm, factor p) ≤ ∏ p ∈ (2*m+1).primeFactors, factor p := by
    have f (p) (l : p ∈ (range m).image oddTerm) : 0 ≤ factor p := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp l
      unfold factor oddTerm
      push_cast
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (by positivity),one_mul]
      nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    rw [← prod_sdiff h]
    apply mul_le_of_le_one_left (prod_nonneg fun p l => f p (h l))
    have u (S : Finset ℕ) (w : S ⊆ (range m).image oddTerm) : (∏ p ∈ S, factor p) ≤ 1 := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p S ne ih =>
        rw [prod_insert ne]
        apply le_trans _ (ih ((subset_insert ..).trans w))
        exact mul_le_of_le_one_left (prod_nonneg fun j l => f j (w (mem_insert_of_mem l)))
          (sub_le_self _ (by positivity))
    exact u _ sdiff_subset
  rw [telescope] at g
  have hmul := mul_le_mul_of_nonneg_left g (sq_nonneg (2*(m:ℝ)+1))
  rw [exact_choices _ ⟨m,rfl⟩,countFormula]
  unfold factor at hmul
  push_cast
  have e : (2*(m:ℝ)+1)^2 * ((2*m+3)/(3*(2*m+1))) = (2*m+1)*(2*m+3)/3 := by
    field_simp
  rw [e] at hmul
  linarith

theorem usable_choices (r : ℕ) (o : Odd r) (h : 5≤r) :
    (r:ℝ)^2 / 40 ≤ ((choices r).card:ℝ) := by
  apply le_trans _ (lower_choices r o)
  have t : (5:ℝ) ≤ r := by exact_mod_cast h
  nlinarith [sq_nonneg ((r:ℝ)-5)]


end NutDensity
end
