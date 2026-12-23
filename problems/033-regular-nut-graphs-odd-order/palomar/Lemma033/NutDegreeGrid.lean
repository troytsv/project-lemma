module

public import Lemma033.NutDegreeSlopes
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

section
/-! If the square of one cycle operator agrees with twice the other, only
the constant mode survives. Neither cycle length has to be prime. -/
noncomputable section
open Finset
namespace NutDensity
variable {q r : ℕ} [NeZero q] [NeZero r]

def horizontal (f : Ix q r → ℝ) := pair (1,0) f
def vertical (f : Ix q r → ℝ) := pair (0,1) f

theorem horizontal_zero (o : Odd q) (f : Ix q r → ℝ) (h : ∀ i, horizontal f i = 0) :
    ∀ i, f i=0 := by
  let g : Ix r q → ℝ := fun i => f (i.2,i.1)
  have z (v : Ix r q) : pair (0,1) g v = 0 := h (v.2,v.1)
  exact fun i => pair_inj o 1 g z (i.2,i.1)

theorem vertical_inj (o : Odd r) (f g : Ix q r → ℝ) (h : ∀ i, vertical f i = vertical g i) :
    f=g := by
  funext i
  apply sub_eq_zero.mp
  apply pair_inj o 1 (fun j => f j-g j) _ i
  intro v
  have hv := h v
  unfold vertical pair at hv
  unfold pair
  linarith

private theorem flat_product {n : ℕ} (o : Odd n) {z w : ℂ}
    (hz : z^n=1) (hw : w^n=1) (h : z.re^2 = w.re) : z=1 ∧ w=1 := by
  have u : resonance ({()} : Finset Unit) (fun _ => w) 1 z := by simp [resonance,h]
  have u' := u.square o (fun _ _ => hw) (one_pow n) hz
  simp only [resonance,one_pow,Complex.one_re,card_singleton,Nat.cast_one,one_mul,
    sum_singleton,mul_one,unit_square_re (norm_unit o.pos.ne' hw),
    unit_square_re (norm_unit o.pos.ne' hz),h] at u'
  have a : w.re = 1 := by nlinarith
  have g : w=1 ∨ w=(1:ℂ)⁻¹ := unit_re_eq (norm_unit o.pos.ne' hw) norm_one a
  have b : z=1 ∨ z=(1:ℂ)⁻¹ := unit_square_re_eq o hz (one_pow _) (by rw [h,a]; simp)
  simpa only [inv_one,or_self] using And.intro b g

theorem grid_unique (oq : Odd q) (o : Odd r) (f : Ix q r → ℝ)
    (h : ∀ i, vertical (vertical f) i = 2 * horizontal f i) :
    ∀ i, f i=f 0 := by
  apply flat_freq
  intro k hk
  by_contra hf
  have e := congrArg (freq k) (funext h)
  change freq k (pair (0,1) (pair (0,1) f)) = freq k (fun i => 2*pair (1,0) f i) at e
  rw [freq_pair,freq_pair,freq_mul,freq_pair,← mul_assoc,← mul_assoc] at e
  have a := mul_right_cancel₀ hf e
  rw [show wave k (0,1) = phase k.2 1 by simp [wave,phase],
    show wave k (1,0) = phase k.1 1 by simp [wave,phase],
    ← Complex.ofReal_mul,← Complex.ofReal_mul, Complex.ofReal_inj] at a
  have v : phase k.2 1 ^ (q*r) = 1 := by rw [mul_comm,pow_mul,phase_order,one_pow]
  have u : phase k.1 1 ^ (q*r) = 1 := by rw [pow_mul,phase_order,one_pow]
  obtain ⟨i,j⟩ := flat_product (oq.mul o) v u (by linarith)
  exact hk (Prod.ext (phase_flat j) (phase_flat i))

end NutDensity
end
end

section
/-! Three labels on a product of two odd cycles. -/
noncomputable section
open NutInc NutBlocks Classical Finset
namespace NutDensity
namespace Grid

variable {q r : ℕ} [NeZero q] [NeZero r] (a : 3 ≤ q) (b : 3 ≤ r)

omit [NeZero q] in
theorem step (a : 3 ≤ q) : small q 1 := ⟨by decide,by omega⟩

omit [NeZero q] in
theorem one_simple (a : 3 ≤ q) (i : ZMod q) : ¬jump 1 i i := by
  have k := (step a).ne
  rintro (h|h)
  · exact k (add_left_cancel (h.symm.trans (add_zero _).symm))
  · exact k (sub_eq_self.mp h.symm)

def board (a : 3 ≤ q) (b : 3 ≤ r) : Board (Ix q r) (Fin 2) Unit where
  L := times (times (jump 1) (jump 1)) Eq
  R := times (times Eq (jump 1)) Eq
  C := fun i j => jump 1 i.1.1 j.1.1 ∧ i.1.2=j.1.2
  ls := fun h => ⟨⟨jump_sym h.1.1,jump_sym h.1.2⟩,h.2.symm⟩
  rs := fun h => ⟨⟨h.1.1.symm,jump_sym h.1.2⟩,h.2.symm⟩
  li := fun _ h => one_simple a _ h.1.1
  ri := fun _ h => one_simple b _ h.1.2

abbrev graph (a : 3 ≤ q) (b : 3 ≤ r) := (board a b).graph

include a in
theorem across (f : Ix q r → ℝ) (v : Ix q r) :
    row (times (jump 1) Eq) f v = horizontal f v := by
  obtain ⟨i,z⟩ := v
  rw [prodRow,jump_row (step a)]
  simp only [Nat.cast_one,row,sum_ite_eq,mem_univ,ite_true]
  change _ = f (i+1,z+0) + f (i-1,z-0)
  rw [add_zero,sub_zero]

include a b in
theorem diag_row (f : Ix q r → ℝ) (v : Ix q r) :
    row (times (jump 1) (jump 1)) f v = horizontal (vertical f) v := by
  obtain ⟨i,z⟩ := v
  rw [prodRow,jump_row (step a),jump_row (step b),jump_row (step b)]
  simp only [Nat.cast_one,horizontal,vertical,pair,Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero]

theorem left_row (w : Vert q r 2 → ℝ) (v : Ix q r) (i : Fin 2) :
    row (graph a b).Adj w (left v i) =
      horizontal (vertical (fun j => w (left j i))) v +
      horizontal (fun j => w (right j)) v := by
  rw [row,Fintype.sum_sum_type]
  change row (times (times (jump 1) (jump 1)) Eq) (fun p => w (.inl p)) (v,i) +
    ∑ p : Ix q r × Unit, (@ite ℝ (jump 1 v.1 p.1.1 ∧ v.2=p.1.2) (propDecidable _) (w (.inr p)) 0) = _
  rw [prodRow,← diag_row a b,← across a,Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [row,sum_ite_eq,mem_univ,ite_true,left]
  · simp only [Fintype.sum_unique,row,times,right]
    rfl

theorem right_row (w : Vert q r 2 → ℝ) (v : Ix q r) :
    row (graph a b).Adj w (right v) =
      vertical (fun j => w (right j)) v +
      horizontal (fun j => ∑ i : Fin 2, w (left j i)) v := by
  rw [row,Fintype.sum_sum_type,add_comm]
  change row (times (times Eq (jump 1)) Eq) (fun p => w (.inr p)) (v,()) +
    ∑ p : Ix q r × Fin 2, (@ite ℝ (jump 1 p.1.1 v.1 ∧ p.1.2=v.2) (propDecidable _) (w (.inl p)) 0) = _
  rw [prodRow,index_row (step b),Nat.cast_one,← across a,Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [row,Fintype.sum_unique,ite_true,right]
    rfl
  · unfold row
    apply sum_congr rfl
    intro j _
    have e : jump 1 j.1 v.1 ∧ j.2=v.2 ↔ times (jump 1) Eq v j :=
      and_congr ⟨jump_sym,jump_sym⟩ eq_comm
    by_cases h : times (jump 1) Eq v j
    · simp only [ite_eq_left h,ite_eq_left (e.mpr h),left]
    · simp only [ite_eq_right h,ite_eq_right (mt e.mp h),sum_const_zero]

end Grid
end NutDensity
end
end

section
noncomputable section
open NutInc Nut19 NutBlocks Classical Finset
namespace NutDensity.Grid
variable {q r : ℕ} [NeZero q] [NeZero r] (a : 3 ≤ q) (b : 3 ≤ r)

theorem degree : regularDegree (graph a b) 6 := by
  intro v
  have h : row (graph a b).Adj (fun _ => 1) v=(6:ℝ) := by
    rcases v with ⟨w,i⟩|⟨w,⟨⟩⟩
    · change row (graph a b).Adj _ (left w i) = _
      rw [left_row]
      norm_num [vertical,horizontal,pair]
    · change row (graph a b).Adj _ (right w) = _
      rw [right_row]
      norm_num [vertical,horizontal,pair]
  rw [row,count.cast,mul_one] at h
  exact_mod_cast h

theorem first (o : Odd q) (w : Vert q r 2 → ℝ) (h : InAdjKernel (graph a b) w) (i : Fin 2) :
    ∀ v, vertical (fun z => w (left z i)) v = -w (right v) := by
  let f := fun z => w (left z i)
  let g := fun z => w (right z)
  have t (v : Ix q r) : horizontal (fun z => vertical f z + g z) v = 0 := by
    have e : horizontal (vertical f) v + horizontal g v = 0 :=
      (left_row a b w v i).symm.trans (h _)
    change (vertical f _ + g _) + (vertical f _ + g _) = 0
    unfold horizontal pair at e
    linarith
  exact fun v => eq_neg_of_add_eq_zero_left (horizontal_zero o _ t v)

theorem grid_nut (o : Odd q) (u : Odd r) : IsNut (graph a b) := by
  refine ⟨⟨right 0⟩,kernelLine q r 2,?_,fun w => ⟨fun h => ?_,?_⟩⟩
  · rintro (x|y)
    · exact one_ne_zero
    · change -(↑(2:ℕ):ℝ) ≠ 0
      norm_num
  · let f := fun z => w (left z 0)
    let g := fun z => w (right z)
    have eq (i : Fin 2) (v) : w (left v i) = f v :=
      congrFun (vertical_inj u (fun z => w (left z i)) f
        (fun z => (first a b o w h i z).trans (first a b o w h 0 z).symm)) v
    have eg : g = fun z => -(vertical f z) := by
      funext z
      exact (neg_neg _).symm.trans (congrArg Neg.neg (first a b o w h 0 z).symm)
    have e (v) : vertical (vertical f) v = 2 * horizontal f v := by
      have t := (right_row a b w v).symm.trans (h _)
      change vertical g v + horizontal (fun z => ∑ i, w (left z i)) v = 0 at t
      simp only [Fin.sum_univ_two,eq,eg,vertical,horizontal,pair] at t ⊢
      linarith
    have k := grid_unique o u f e
    refine ⟨f 0,?_⟩
    rintro (⟨v,i⟩|⟨v,⟨⟩⟩)
    · exact (eq i v).trans ((k v).trans (mul_one _).symm)
    · change g v = f 0 * -(↑(2:ℕ):ℝ)
      rw [eg]
      simp only [vertical,pair,k,Nat.cast_ofNat]
      ring
  · rintro ⟨c,h⟩ i
    have m : InAdjKernel (graph a b) (kernelLine q r 2) := by
      rintro (⟨v,j⟩|⟨v,⟨⟩⟩)
      · change row (graph a b).Adj (kernelLine q r 2) (left v j) = 0
        rw [left_row]
        norm_num [kernelLine,stack,vertical,horizontal,pair,left,right]
      · change row (graph a b).Adj (kernelLine q r 2) (right v) = 0
        rw [right_row]
        norm_num [kernelLine,stack,vertical,horizontal,pair,left,right]
    change row (graph a b).Adj w i = 0
    rw [funext h,row]
    simp only [← mul_ite_zero,← mul_sum]
    exact mul_eq_zero_of_right c (m i)

end NutDensity.Grid
end
end

section
noncomputable section
open NutBlocks NutInc Nut19
namespace NutDensity
def regularOrder (N d : ℕ) :=
  ∃ (W : Type) (_ : Fintype W), Fintype.card W = N ∧
    ∃ G : SimpleGraph W, IsNut G ∧ HasVertexOrbits G 2 ∧ HasEdgeOrbits G 3 ∧ regularDegree G d

namespace Grid
variable {q r : ℕ} [NeZero q] [NeZero r] (a : 3 ≤ q) (b : 3 ≤ r)

omit [NeZero q] [NeZero r] in
theorem moves {p : Equiv.Perm (ZMod q)} {s : Equiv.Perm (ZMod r)}
    (hp : ∀ k, preserves (jump k) p) (hs : ∀ k, preserves (jump k) s) (u : Equiv.Perm (Fin 2)) :
    (board a b).Motion ((p.prodCongr s).prodCongr u,u)
      ((p.prodCongr s).prodCongr (Equiv.refl _),Equiv.refl _) :=
  ⟨fun _ => rfl,fun _ => rfl,
    fun _ _ => and_congr (and_congr (hp _ _ _) (hs _ _ _)) u.injective.eq_iff,
    fun _ _ => and_congr (and_congr p.injective.eq_iff (hs _ _ _)) Iff.rfl,
    fun _ _ => and_congr (hp _ _ _) s.injective.eq_iff⟩

omit [NeZero q] in
theorem reach (i j : ZMod q) :
    ∃ s : Equiv.Perm (ZMod q), (∀ k, preserves (jump k) s) ∧ s i = j := by
  obtain ⟨s,hs,v,_⟩ := line_map (show jump 1 i (i+(1:ℕ)) from Or.inl rfl)
    (show jump 1 j (j+(1:ℕ)) from Or.inl rfl)
  exact ⟨s,hs,v⟩

omit [NeZero q] [NeZero r] in
theorem pattern : (board a b).Pattern := by
  refine ⟨⟨⟨((0,0),0),((0+↑(1:ℕ),0+↑(1:ℕ)),0),⟨.inl rfl,.inl rfl⟩,rfl⟩,?_⟩,
    ⟨⟨((0,0),()),((0,0+↑(1:ℕ)),()),⟨rfl,.inl rfl⟩,rfl⟩,?_⟩,
    fun ⟨⟨i,z⟩,_⟩ => ⟨((i+(1:ℕ),z),()),.inl rfl,rfl⟩,
    fun ⟨⟨i,z⟩,_⟩ => ⟨((i-(1:ℕ),z),0),.inl (sub_add_cancel ..).symm,rfl⟩,?_⟩
  · rintro ⟨⟨i,z⟩,l⟩ ⟨⟨j,w⟩,m⟩ ⟨⟨k,r'⟩,n⟩ ⟨⟨v,c⟩,d⟩ h g
    obtain ⟨p,hp,pi,pj⟩ := line_map h.1.1 g.1.1
    obtain ⟨s,hs,si,sj⟩ := line_map h.1.2 g.1.2
    have e : l=m := h.2
    have f : n=d := g.2
    subst m d
    refine ⟨_,_,moves a b hp hs (Equiv.swap l n),Or.inl ⟨?_,?_⟩⟩
    · exact Prod.ext (Prod.ext pi si) (by simp)
    · exact Prod.ext (Prod.ext pj sj) (by simp)
  · rintro ⟨⟨i,z⟩,⟨⟩⟩ ⟨⟨j,w⟩,⟨⟩⟩ ⟨⟨k,r'⟩,⟨⟩⟩ ⟨⟨v,c⟩,⟨⟩⟩ h g
    obtain ⟨p,hp,pi⟩ := reach i k
    obtain ⟨s,hs,si,sj⟩ := line_map h.1.2 g.1.2
    have e : i=j := h.1.1
    have d : k=v := g.1.1
    subst j v
    exact ⟨_,_,(moves a b hp hs (Equiv.refl _)).rev,
      Or.inl ⟨Prod.ext (Prod.ext pi si) rfl,Prod.ext (Prod.ext pi sj) rfl⟩⟩
  · rintro ⟨⟨i,z⟩,l⟩ ⟨⟨j,w⟩,⟨⟩⟩ ⟨⟨k,r'⟩,n⟩ ⟨⟨v,c⟩,⟨⟩⟩ h g
    obtain ⟨p,hp,pi,pj⟩ := line_map h.1 g.1
    obtain ⟨s,hs,si⟩ := reach z r'
    have e : z=w := h.2
    have d : r'=c := g.2
    subst w c
    exact ⟨_,_,moves a b hp hs (Equiv.swap l n),
      Prod.ext (Prod.ext pi si) (by simp), Prod.ext (Prod.ext pj si) rfl⟩

omit [NeZero q] [NeZero r] in
theorem construct (a : 3 ≤ q) (b : 3 ≤ r) (o : Odd q) (u : Odd r) :
    regularOrder (3*(q*r)) 6 := by
  let : NeZero q := ⟨o.pos.ne'⟩
  let : NeZero r := ⟨u.pos.ne'⟩
  have c : Fintype.card (Vert q r 2) = 3*(q*r) :=
    (card_vert ..).trans (mul_assoc 3 q r)
  have odd : Odd (Fintype.card (Vert q r 2)) := by rw [c]; exact (show Odd 3 by decide).mul (o.mul u)
  have v := (pattern a b).witness odd (grid_nut a b o u)
  exact ⟨Vert q r 2,inferInstance,c,graph a b,v.2.1,v.2.2.1,v.2.2.2,degree a b⟩

end Grid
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

/-- The complete small-degree split, with no assumption on the two induced graphs. -/
theorem low (o : Odd (Fintype.card W)) (nut : IsNut G) (ed : HasEdgeOrbits G 3)
    (r : regularDegree G d) (lt : d≤6) :
    d=6 ∧ ∃ i j : Fin 2, i≠j ∧ (∀ v, D.into i v=2) ∧ (∀ v, D.into j v=4) ∧
      3 ≤ Fintype.card (D.Part i) ∧ Odd (Fintype.card (D.Part i)) ∧
      Fintype.card (D.Part j)=2*Fintype.card (D.Part i) ∧
      Fintype.card W=3*Fintype.card (D.Part i) := by
  obtain ⟨x⟩ := nut.1
  have pos := degree_pos r ed
  have h := D.common o nut r pos
  have k := D.valence r x
  have l (v) : D.into 1 v = D.into 1 x := by
    have := D.valence r v
    rw [h v x] at this
    omega
  have A := D.part_count o r pos (fun v => h v x)
  have B := D.part_count o r pos l
  have size := D.card 0 1 (by decide)
  have ne : D.into 0 x ≠ D.into 1 x := by
    intro e
    have t := A.2.2
    rw [e,B.2.2] at t
    have s := Nat.eq_of_mul_eq_mul_right pos t
    rw [Nat.odd_iff] at o
    omega
  have sp : d=6 ∧ ((D.into 0 x=2 ∧ D.into 1 x=4) ∨
      (D.into 0 x=4 ∧ D.into 1 x=2)) := by
    have a := Nat.even_iff.mp A.2.1
    have b := Nat.even_iff.mp B.2.1
    omega
  refine ⟨sp.1,?_⟩
  have choose : ∃ i j : Fin 2, i≠j ∧ (∀ v, D.into i v=2) ∧ (∀ v, D.into j v=4) := by
    rcases sp.2 with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨0,1,by decide,fun v => (h v x).trans a,fun v => (l v).trans b⟩
    · exact ⟨1,0,by decide,fun v => (l v).trans b,fun v => (h v x).trans a⟩
  obtain ⟨i,j,ij,a,b⟩ := choose
  refine ⟨i,j,ij,a,b,?_⟩
  have m := (D.part_count o r pos a).2.2
  rw [sp.1] at m
  have t := D.card i j ij
  obtain ⟨u⟩ := D.full i
  have v : D.into i u.val < Fintype.card (D.Part i) :=
    count.lt (P:=fun y : D.Part i => G.Adj u.val y.val) (x:=u) (G.loopless.irrefl _)
  rw [a] at v
  rw [Nat.odd_iff] at o
  rw [Nat.odd_iff]
  omega

end Colours
end NutDensity
end
end

section
noncomputable section
open Nut19 NutBlocks Classical Finset
namespace NutDensity.Colours
variable {W : Type} [Fintype W] {G : SimpleGraph W}
variable (D : Colours G) (i : Fin 2)

def restricted : Subgroup (Equiv.Perm (D.Part i)) where
  carrier := {u | ∃ g : G ≃g G, D.perm i g = u}
  one_mem' := ⟨SimpleGraph.Iso.refl,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨h.trans g,rfl⟩
  inv_mem' := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.symm,rfl⟩

variable {i} {p : ℕ} [Fact p.Prime]

theorem translations (n : Fintype.card (D.Part i)=p) :
    ∃ e : ZMod p ≃ D.Part i, ∀ a, ∃ g : G ≃g G, ∀ z, g (e z).val = (e (z+a)).val := by
  have := D.full i
  obtain ⟨f,h,e,s⟩ := prime_perm (D.restricted i) n (fun x y => by
    obtain ⟨g,u⟩ := D.move x y
    exact ⟨D.perm i g,⟨g,rfl⟩,Subtype.ext u⟩)
  obtain ⟨g,rfl⟩ : ∃ g : G ≃g G, D.perm i g = f := h
  have aux (k : ℕ) : ∃ u : G ≃g G, ∀ z, u (e z).val = (e (z+k)).val := by
    induction k with
    | zero => exact ⟨SimpleGraph.Iso.refl,fun z => by rw [Nat.cast_zero,add_zero]; rfl⟩
    | succ k ih =>
      obtain ⟨u,a⟩ := ih
      refine ⟨u.trans g,fun z => ?_⟩
      change g (u (e z).val) = _
      rw [a,Nat.cast_succ,← add_assoc,s]
      rfl
  exact ⟨e,fun a => by simpa only [ZMod.natCast_zmod_val] using aux a.val⟩

theorem card_at (k : ∀ v, D.into i v=2) (e : ZMod p ≃ D.Part i) (v : W) :
    (univ.filter fun z => G.Adj v (e z).val).card = 2 :=
  (count.relabel e (P:=fun z => G.Adj v (e z).val)
    (Q:=fun z : D.Part i => G.Adj v z.val) (fun _ => Iff.rfl)).trans (k v)

structure Cycle (D : Colours G) (i : Fin 2) (p : ℕ) where
  e : ZMod p ≃ D.Part i
  shift : ∀ a, ∃ g : G ≃g G, ∀ z, g (e z).val=(e (z+a)).val
  edge : ∀ z w, G.Adj (e z).val (e w).val ↔ w=z+1 ∨ w=z-1

theorem cycle (n : Fintype.card (D.Part i)=p) (lo : 3≤p) (k : ∀ v, D.into i v=2) :
    Nonempty (Cycle D i p) := by
  obtain ⟨e,h⟩ := D.translations n
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<(univ.filter fun z =>
      G.Adj (e 0).val (e z).val).card from (D.card_at k e _).symm ▸ (by decide : 0<2))
  have step := (mem_filter.mp ha).2
  have ne : a≠0 := by rintro rfl; exact G.loopless.irrefl _ step
  let E := (Equiv.mulRight₀ a ne).trans e
  have sh (t) : ∃ g : G ≃g G, ∀ z, g (E z).val=(E (z+t)).val := by
    obtain ⟨g,u⟩ := h (t*a)
    exact ⟨g,fun z => by change g (e (z*a)).val=(e ((z+t)*a)).val; rw [u,add_mul]⟩
  have next (z) : G.Adj (E z).val (E (z+1)).val := by
    obtain ⟨g,u⟩ := h (z*a)
    change G.Adj (e (z*a)).val (e ((z+1)*a)).val
    have edge := g.map_rel_iff.mpr step
    rw [u,u,zero_add] at edge
    rwa [add_mul,one_mul,add_comm (z*a)]
  refine ⟨E,sh,fun z w => ?_⟩
  have b : G.Adj (E z).val (E (z-1)).val := by simpa using (next (z-1)).symm
  have anti : (1 : ZMod p) ≠ -1 := by
    simpa using (show small p 1 from ⟨by decide,by omega⟩).anti
  have diff : z+1 ≠ z-1 := by
    rw [sub_eq_add_neg]
    exact fun eq => anti (add_left_cancel eq)
  have eq : ({z+1,z-1} : Finset (ZMod p)) = univ.filter fun r => G.Adj (E z).val (E r).val :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,next,b])
      (by rw [D.card_at k E,card_pair diff])
  simpa using (show w ∈ (univ.filter fun r => G.Adj (E z).val (E r).val) ↔
    w ∈ ({z+1,z-1} : Finset (ZMod p)) by rw [eq])

end NutDensity.Colours
end
end

section
noncomputable section
open Nut19 NutBlocks Classical Finset
namespace NutDensity.Colours.Cycle
variable {W : Type} {G : SimpleGraph W} {D : Colours G} {i : Fin 2}
variable {p : ℕ} (C : D.Cycle i p)

def act (g : G ≃g G) : Equiv.Perm (ZMod p) :=
  C.e.trans ((D.perm i g).trans C.e.symm)

theorem acted (g : G ≃g G) (z : ZMod p) :
    (C.e (C.act g z)).val = g (C.e z).val := by
  simp only [act,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem adjacent (g : G ≃g G) (z w : ZMod p) (h : w=z+1 ∨ w=z-1) :
    C.act g w=C.act g z+1 ∨ C.act g w=C.act g z-1 := by
  rw [← C.edge,C.acted,C.acted,g.map_rel_iff]
  exact (C.edge ..).mpr h

variable [NeZero p]

theorem affine (g : G ≃g G) :
    ∃ a b : ZMod p, (b=1 ∨ b= -1) ∧ ∀ z, C.act g z = a + z*b := by
  let f := C.act g
  let a := f 0
  let b := f 1 - a
  have h1 : b=1 ∨ b= -1 := by
    have u : f 1=f 0+1 ∨ f 1=f 0-1 := C.adjacent g 0 1 (.inl (by simp))
    rcases u with u|u
    · left; change f 1 - f 0 = _; rw [u]; ring
    · right; change f 1 - f 0 = _; rw [u]; ring
  have lin (z) : f (z+1+1) = 2*f (z+1)-f z := by
    have u : f z=f (z+1)+1 ∨ f z=f (z+1)-1 := C.adjacent g (z+1) z (.inr (by simp))
    have v : f (z+1+1)=f (z+1)+1 ∨ f (z+1+1)=f (z+1)-1 :=
      C.adjacent g (z+1) _ (.inl rfl)
    rcases u with u|u <;> rcases v with v|v
    · have nz : z=z+1+1 := f.injective (u.trans v.symm)
      linear_combination u+v-nz
    · linear_combination u+v
    · linear_combination u+v
    · have nz : z=z+1+1 := f.injective (u.trans v.symm)
      linear_combination u+v+nz
  have aux (k : ℕ) : f k=a+(k:ZMod p)*b ∧ f ((k:ZMod p)+1)=a+((k:ZMod p)+1)*b := by
    induction k with
    | zero => simp [a,b]
    | succ k ih =>
      rw [Nat.cast_succ]
      exact ⟨ih.2,by rw [lin,ih.2,ih.1]; ring⟩
  exact ⟨a,b,h1,fun z => by simpa only [ZMod.natCast_zmod_val] using (aux z.val).1⟩

end NutDensity.Colours.Cycle
end
end

section
noncomputable section
open Nut19 NutBlocks Classical Finset
namespace NutDensity.Colours.Cycle
variable {W : Type} {G : SimpleGraph W} {D : Colours G} {i j : Fin 2}
variable {p : ℕ} [Fact p.Prime] (C : D.Cycle i p)

def pair (v : D.Part j) : Finset (ZMod p) := univ.filter fun z => G.Adj v.val (C.e z).val
def centre (v : D.Part j) := ∑ z ∈ C.pair v, z

theorem transport (g : G ≃g G) (v : D.Part j) {x y : ZMod p}
    (h : C.pair v={x,y}) : C.pair (D.perm j g v)={C.act g x,C.act g y} := by
  ext z
  obtain ⟨z,rfl⟩ := (C.act g).surjective z
  have a : C.act g z ∈ C.pair (D.perm j g v) ↔ z ∈ C.pair v := by
    simp only [pair,mem_filter,mem_univ,true_and,C.acted]
    exact g.map_rel_iff
  rw [a,h]
  simp

theorem add_pair (v : D.Part j) {x y : ZMod p} (ne : x≠y)
    (h : C.pair v={x,y}) : C.centre v=x+y := by
  simp [centre,h,ne]

variable [Fintype W] (k : ∀ v, D.into i v=2)
include k

theorem endpoints (v : D.Part j) : ∃ x y, x≠y ∧ C.pair v={x,y} :=
  card_eq_two.mp (D.card_at k C.e _)

theorem centres_act (g : G ≃g G) {a b : ZMod p}
    (h : ∀ z, C.act g z=a+z*b) (v : D.Part j) :
    C.centre (D.perm j g v) = 2*a+C.centre v*b := by
  obtain ⟨x,y,ne,q⟩ := C.endpoints k v
  rw [C.add_pair _ ((C.act g).injective.ne ne) (C.transport g v q),
    C.add_pair _ ne q,h,h]
  ring

theorem same (o : Odd p) (v w : D.Part j) (h : C.centre v=C.centre w)
    (y : D.Part i) : G.Adj v.val y.val ↔ G.Adj w.val y.val := by
  obtain ⟨g,u⟩ := D.move v w
  have eg : D.perm j g v=w := Subtype.ext u
  obtain ⟨a,b,b₁,hg⟩ := C.affine g
  obtain ⟨s,t,ne,q⟩ := C.endpoints k v
  have ht := C.transport g v q
  have l := C.centres_act k g hg v
  rw [eg,hg,hg] at ht
  rw [eg,← h,C.add_pair v ne q] at l
  have U : IsUnit (2 : ZMod p) := by
    simpa using (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr o)
  have eq : C.pair v=C.pair w := by
    rw [q,ht]
    rcases b₁ with rfl|rfl
    · have aa : a=0 := U.mul_left_cancel (by linear_combination -l)
      simp [aa]
    · have aa : a=s+t := U.mul_left_cancel (by linear_combination -l)
      rw [aa,show s+t+s*(-1)=t by ring,show s+t+t*(-1)=s by ring,pair_comm]
  obtain ⟨z,rfl⟩ := C.e.surjective y
  simpa [pair] using (show z∈C.pair v ↔ z∈C.pair w by rw [eq])

theorem bins (o : Odd p) (n : Fintype.card (D.Part j)=2*p) (z : ZMod p) :
    count (fun v : D.Part j => C.centre v=z) = 2 := by
  have U : IsUnit (2 : ZMod p) := by
    simpa using (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr o)
  have col (w : ZMod p) : count (fun v : D.Part j => C.centre v=w) =
      count (fun v : D.Part j => C.centre v=z) := by
    have b : Function.Surjective (fun x : ZMod p => 2*x) :=
      Finite.surjective_of_injective (fun _ _ h => U.mul_left_cancel h)
    obtain ⟨a,ha⟩ := b (z-w)
    change 2*a=z-w at ha
    obtain ⟨g,sh⟩ := C.shift a
    have hg (x) : C.act g x = a+x*1 := by
      apply C.e.injective
      apply Subtype.ext
      rw [C.acted,sh,mul_one,add_comm]
    apply count.relabel (D.perm j g)
    intro v
    rw [C.centres_act k g hg,mul_one,ha]
    constructor <;> intro e <;> linear_combination e
  have row (v : D.Part j) : count (fun w => C.centre v=w) = 1 := by
    exact card_eq_one.mpr ⟨C.centre v,by ext u; simp [eq_comm]⟩
  have t := count.constant (fun v w => C.centre v=w) row col
  rw [n,ZMod.card,mul_one,mul_comm 2] at t
  exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos t.symm

end NutDensity.Colours.Cycle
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

theorem internal (ij : i≠j) (k : ∀ v, D.into i v=2) (l : ∀ v, D.into j v=4)
    (ed : HasEdgeOrbits G 3) {x y u v : D.Part j}
    (a : G.Adj x.val y.val) (b : G.Adj u.val v.val) :
    ∃ g : G ≃g G, (D.perm j g x=u ∧ D.perm j g y=v) ∨
      (D.perm j g x=v ∧ D.perm j g y=u) := by
  obtain ⟨f,_,orbit⟩ := ed
  have lab {s t m n : W} (p : G.Adj s t) (q : G.Adj m n)
      (eq : f ⟨s(s,t),p⟩=f ⟨s(m,n),q⟩) :
      (D.c s).val+(D.c t).val=(D.c m).val+(D.c n).val := by
    obtain ⟨g,h⟩ := (orbit ..).mp eq
    have e : s(g s,g t) = s(m,n) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [D.keep,add_comm]
  obtain ⟨p⟩ := D.full i
  obtain ⟨q,e⟩ := neighbour p.val (by rw [k]; decide : 0<D.into i p.val)
  obtain ⟨r,m⟩ := neighbour p.val (by rw [l]; decide : 0<D.into j p.val)
  let E : G.edgeSet := ⟨s(p.val,q.val),e⟩
  let M : G.edgeSet := ⟨s(p.val,r.val),m⟩
  have ne : f E≠f M := by
    intro h; have t := lab e m h
    rw [p.property,q.property,r.property] at t
    omega
  have sep {s t : D.Part j} (h : G.Adj s.val t.val) :
      f ⟨s(s.val,t.val),h⟩ ≠ f E ∧ f ⟨s(s.val,t.val),h⟩ ≠ f M := by
    constructor
    · intro w; have z := lab h e w
      rw [s.property,t.property,p.property,q.property] at z
      omega
    · intro w; have z := lab h m w
      rw [s.property,t.property,p.property,r.property] at z
      omega
  have fa := sep (s:=x) (t:=y) a
  have fb := sep (s:=u) (t:=v) b
  have same : f ⟨s(x.val,y.val),a⟩ = f ⟨s(u.val,v.val),b⟩ := by omega
  obtain ⟨g,h⟩ := (orbit ..).mp same
  have t : s(g x.val,g y.val) = s(u.val,v.val) := congrArg Subtype.val h
  exact ⟨g,(Sym2.eq_iff.mp t).imp (fun z => ⟨Subtype.ext z.1,Subtype.ext z.2⟩)
    (fun z => ⟨Subtype.ext z.1,Subtype.ext z.2⟩)⟩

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
noncomputable section
open Nut19 NutBlocks Classical Finset
namespace NutDensity.Colours
variable {W : Type} [Fintype W] {G : SimpleGraph W} {D : Colours G} {i j : Fin 2}
variable {p : ℕ} [Fact p.Prime] (C : D.Cycle i p)

theorem Cycle.distance (ij : i≠j) (k : ∀ v, D.into i v=2) (l : ∀ v, D.into j v=4)
    (ed : HasEdgeOrbits G 3) {x y u v : D.Part j}
    (a : G.Adj x.val y.val) (b : G.Adj u.val v.val) :
    C.centre v=C.centre u+(C.centre y-C.centre x) ∨
    C.centre v=C.centre u-(C.centre y-C.centre x) := by
  obtain ⟨g,eq⟩ := internal ij k l ed (x:=x) (y:=y) (u:=u) (v:=v) a b
  obtain ⟨c,d,h,e⟩ := C.affine g
  have A := C.centres_act k g e x
  have B := C.centres_act k g e y
  rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h with rfl|rfl
  · left; linear_combination B-A
  · right; linear_combination B-A
  · right; linear_combination A-B
  · left; linear_combination A-B

def bag {X : Type} [Fintype X] (P : X → Prop) := univ.filter P

theorem bag_mem {X : Type} [Fintype X] {P : X → Prop} {x : X} : x ∈ bag P ↔ P x := by
  simp [bag]

theorem Cycle.filled (ij : i≠j) (k : ∀ v, D.into i v=2) (l : ∀ v, D.into j v=4)
    (ed : HasEdgeOrbits G 3) (o : Odd p) (n : Fintype.card (D.Part j)=2*p)
    (x y : D.Part j) (a : G.Adj x.val y.val) (u v : D.Part j) :
    G.Adj u.val v.val ↔ C.centre v=C.centre u+(C.centre y-C.centre x) ∨
      C.centre v=C.centre u-(C.centre y-C.centre x) := by
  let P := fun w : D.Part j => G.Adj u.val w.val
  let F := fun z => bag (fun w : D.Part j => C.centre w=z)
  let a₁ := C.centre u+(C.centre y-C.centre x)
  let a₂ := C.centre u-(C.centre y-C.centre x)
  have sub : bag P ⊆ F a₁ ∪ F a₂ := by
    intro w h
    rw [mem_union,bag_mem,bag_mem]
    exact C.distance ij k l ed (x:=x) (y:=y) (u:=u) (v:=w) a ((bag_mem (P:=P)).mp h)
  have s (z) : (F z).card=2 := C.bins k o n z
  have c : (bag P).card=4 := l u.val
  have eq := eq_of_subset_of_card_le sub ((card_union_le _ _).trans (by rw [s,s,c]))
  have h := show v ∈ bag P ↔ v ∈ F a₁ ∪ F a₂ by rw [eq]
  rw [bag_mem,mem_union,bag_mem,bag_mem] at h
  exact h

theorem Cycle.impossible (ij : i≠j) (k : ∀ v, D.into i v=2) (l : ∀ v, D.into j v=4)
    (ed : HasEdgeOrbits G 3) (o : Odd p) (n : Fintype.card (D.Part j)=2*p)
    (nut : IsNut G) : IsEmpty (D.Cycle i p) := by
  refine ⟨fun T => ?_⟩
  have size : (bag (fun w : D.Part j => T.centre w=0)).card=2 := T.bins k o n 0
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp size
  have eq : T.centre x=T.centre y := by
    have z (v : D.Part j) (h : v ∈ ({x,y} : Finset (D.Part j))) : T.centre v=0 :=
      (bag_mem (P:=fun w : D.Part j => T.centre w=0)).mp (e.symm ▸ h)
    exact (z x (by simp)).trans (z y (by simp)).symm
  obtain ⟨z⟩ := D.full i
  have sep (v : D.Part j) : z.val≠v.val := fun h => ij
    (z.property.symm.trans ((congrArg D.c h).trans v.property))
  obtain ⟨w,h⟩ := neighbour x.val (show 0 < D.into j x.val by rw [l]; decide)
  apply pair_distinct nut (fun e => ne (Subtype.ext e)) (sep x) (sep y)
  intro v
  rcases D.cases v i j ij with a|a
  · exact T.same k o x y eq ⟨v,a⟩
  let u : D.Part j := ⟨v,a⟩
  change G.Adj x.val u.val ↔ G.Adj y.val u.val
  rw [T.filled ij k l ed o n x w h x u,T.filled ij k l ed o n x w h y u,eq]

end NutDensity.Colours
end
end

section
noncomputable section
open Nut19 NutBlocks Classical Finset
namespace NutDensity
variable {N d : ℕ}

/-- An arithmetic constraint, independent of a chosen construction. -/
theorem regular_limits (o : Odd N) (h : regularOrder N d) :
    Even d ∧ ¬ Nat.Coprime N d := by
  obtain ⟨W,fin,rfl,G,nut,⟨c,onto,orb⟩,ed,r⟩ := h
  let D : Colours G := ⟨c,onto,orb⟩
  obtain ⟨x⟩ := nut.1
  have pos := degree_pos r ed
  have a := D.part_count o r pos (i:=0) (fun v => D.common o nut r pos v x)
  have b := D.card 0 1 (by decide)
  have p (i) : 0<Fintype.card (D.Part i) := by have := D.full i; exact Fintype.card_pos
  refine ⟨degree_even o r,fun e => ?_⟩
  have dv : Fintype.card W ∣ Fintype.card (D.Part 0) :=
    e.dvd_of_dvd_mul_right ⟨_,a.2.2.symm⟩
  have := Nat.le_of_dvd (p 0) dv
  have := p 1
  omega

theorem six_only (o : Odd N) (lt : d≤6) (h : regularOrder N d) :
    d=6 ∧ ∃ m : ℕ, N=3*m ∧ Odd m ∧ 3≤m ∧ ¬ m.Prime := by
  obtain ⟨W,fin,rfl,G,nut,⟨c,onto,orb⟩,ed,r⟩ := h
  let D : Colours G := ⟨c,onto,orb⟩
  obtain ⟨eq,i,j,ij,k,l,t,odd,n,tot⟩ := D.low o nut ed r lt
  refine ⟨eq,_,tot,odd,t,fun prime => ?_⟩
  let : Fact (Fintype.card (D.Part i)).Prime := ⟨prime⟩
  obtain ⟨C⟩ := D.cycle rfl t k
  exact (Colours.Cycle.impossible ij k l ed odd n nut).false C

/-- Complete spectrum up through degree eight at odd order, for the original
full-group counts and the real adjacency kernel. -/
theorem spectrum (o : Odd N) (lt : d≤8) :
    regularOrder N d ↔ d=6 ∧ ∃ m : ℕ, N=3*m ∧ Odd m ∧ 3≤m ∧ ¬ m.Prime := by
  constructor
  · intro h
    obtain ⟨even,ne⟩ := regular_limits o h
    have e : d≠8 := by
      rintro rfl
      exact ne (show Nat.Coprime N (2^3) from (Nat.coprime_two_left.mpr o).symm.pow_right 3)
    rw [Nat.even_iff] at even
    exact six_only o (by omega) h
  rintro ⟨rfl,m,rfl,om,t,np⟩
  obtain ⟨q,r,hq,hr,eq⟩ :=
    (Nat.not_prime_iff_exists_mul_eq (show 2≤m by omega)).mp np
  subst m
  obtain ⟨a,b⟩ := Nat.odd_mul.mp om
  have one : q ≠ 1 := fun e => by simp [e] at hr
  have two : r ≠ 1 := fun e => by simp [e] at hq
  exact Grid.construct (by have := Nat.odd_iff.mp a; omega)
    (by have := Nat.odd_iff.mp b; omega) a b

end NutDensity
end
end

section
/-! Diagonal cross edges cannot occur at odd order in the regular case. -/
noncomputable section
open Nut19 NutBlocks Classical Finset
namespace NutDensity
variable {W : Type} [Fintype W] {G : SimpleGraph W} {d : ℕ}

theorem regular_not_diagonal (o : Odd (Fintype.card W)) (nut : IsNut G)
    (vv : HasVertexOrbits G 2) (r : regularDegree G d) (pos : 0<d) : ¬diagonal G := by
  obtain ⟨c,onto,orb⟩ := vv
  let D : Colours G := ⟨c,onto,orb⟩
  rintro ⟨I,a,u,h,m⟩
  have link {v w} (ne : D.c v≠D.c w) : G.Adj v w ↔ a v=a w :=
    m v w (fun e => ne ((D.orbit ..).mpr (h v w e)))
  obtain ⟨x⟩ := nut.1
  have k (i) (v) : D.into i v=D.into i x := by
    fin_cases i
    · exact D.common o nut r pos v x
    have := D.valence r v
    have := D.valence r x
    have := D.common o nut r pos v x
    change D.into 1 v = D.into 1 x
    omega
  have b (i) := D.part_count o r pos (k i)
  have : Finite (Set.range a) := Set.finite_range _
  let : Fintype (Set.range a) := Fintype.ofFinite _
  have atline (i j : Fin 2) (ne : i≠j) (y : Set.range a) :
      ∃ v, D.c v=j ∧ a v=y.val := by
    obtain ⟨z,hz⟩ := y.property
    rcases D.cases z i j ne with e|e
    · obtain ⟨w,hw⟩ := Colours.neighbour z ((b j).1.trans_eq (k j z).symm)
      exact ⟨w.val,w.property,((link (by rw [e,w.property]; exact ne)).mp hw).symm.trans hz⟩
    exact ⟨z,e,hz⟩
  have even (i j : Fin 2) (ne : i≠j) : Even (Fintype.card (D.Part i)) := by
    let P (v : D.Part i) (y : Set.range a) := a v.val=y.val
    have one (v) : count (P v)=1 :=
      card_eq_one.mpr ⟨⟨_,v.val,rfl⟩,by ext y; simp [P,Subtype.ext_iff,eq_comm]⟩
    have col (y) : count (fun v => P v y)=D.into i x := by
      obtain ⟨v,hv,l⟩ := atline i j ne y
      refine Eq.trans ?_ (k i v)
      apply count.relabel (Equiv.refl _)
      intro w
      change G.Adj v w.val ↔ a w.val=y.val
      rw [link (by rw [hv,w.property]; exact ne.symm),l,eq_comm]
    have g := count.constant P one col
    rw [mul_one] at g
    rw [g]; exact (b i).2.1.mul_left _
  have e := (even 0 1 (by decide)).add (even 1 0 (by decide))
  rw [D.card 0 1 (by decide)] at e
  exact (Nat.not_even_iff_odd.mpr o) e

end NutDensity
end
end
