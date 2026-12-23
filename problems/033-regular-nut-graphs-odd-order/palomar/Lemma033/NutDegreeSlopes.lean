module

public import Lemma033.NutDegreeFourier

@[expose] public section

section
/-! The two equations on the index set. -/
noncomputable section
open Finset
namespace NutDensity
variable {q r t b : ℕ} [NeZero q] [NeZero r]

theorem freq_zero {f : Ix q r → ℝ} (h : ∀ x, f x = 0) (k : Ix q r) :
    freq k f = 0 := by simp [freq,h]

theorem pair_inj (o : Odd r) (u : ZMod r) (f : Ix q r → ℝ)
    (h : ∀ x, pair (0,u) f x = 0) (x : Ix q r) : f x = 0 := by
  have z (k : Ix q r) : freq k f = 0 := by
    have e := freq_zero h k
    rw [freq_pair,wave] at e
    simp only [phase,zero_mul,AddChar.map_zero_eq_one,one_mul] at e
    apply (mul_eq_zero.mp e).resolve_left
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (phase_real_ne o k.2 u))
  have h₀ := inverse f x
  simp only [z,mul_zero,sum_const_zero] at h₀
  have k : (q:ℂ)*r ≠ 0 := mul_ne_zero (by exact_mod_cast NeZero.ne q) (by exact_mod_cast NeZero.ne r)
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h₀.symm).resolve_left k)

private theorem linear_flat {A B C : ℝ} (x : ℕ) {X Y : ℂ}
    (hne : A*B ≠ x*C^2) (hb : B ≠ 0)
    (u : ↑(2*A : ℝ)*X + ↑(2*C : ℝ)*Y = 0)
    (v : ↑(2*B : ℝ)*Y + (x : ℂ)*(↑(2*C : ℝ)*X) = 0) : X=0 ∧ Y=0 := by
  have det := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
  push_cast at det u v
  have a : X=0 := by
    apply mul_left_cancel₀ det
    linear_combination (B:ℂ)/2 * u - (C:ℂ)/2 * v
  have d := Complex.ofReal_ne_zero.mpr hb
  exact ⟨a,by simpa [a,d] using v⟩

variable [Fact q.Prime]

theorem constant_modes (oq : Odd q) (o : Odd r) {S : Finset (ZMod q)} (big : 3 ≤ S.card)
    (ht : 0 < t) (hb : 0 < b) (hs : safe r t b)
    (f g : Ix q r → ℝ)
    (l : ∀ x, layers S t f x + pair (0,b) g x = 0)
    (v : ∀ x, pair (0,1) g x + S.card * pair (0,b) f x = 0) :
    (∀ x, f x = f 0) ∧ (∀ x, g x = g 0) := by
  have both (k : Ix q r) (hk : k ≠ 0) : freq k f = 0 ∧ freq k g = 0 := by
    have hl := freq_zero (f:=fun x => layers S t f x + pair (0,b) g x) l k
    have hr := freq_zero (f:=fun x => pair (0,1) g x + S.card*pair (0,b) f x) v k
    rw [freq_add,freq_layers,freq_pair] at hl
    rw [freq_add,freq_pair,freq_mul,freq_pair,Complex.ofReal_natCast] at hr
    have st (a : ZMod r) : wave k (0,a) = phase k.2 a := by simp [wave,phase]
    rw [st] at hl
    rw [st,st] at hr
    refine linear_flat S.card (X:=freq k f) (Y:=freq k g) (A:=∑ i ∈ S, (wave k (i,t)).re)
      (C:=(phase k.2 b).re) ?_ (phase_real_ne o k.2 1) hl hr
    intro h
    obtain ⟨a,d⟩ := unique_frequency oq o big ht hb hs k.1 k.2 h
    exact hk (Prod.ext a d)
  exact ⟨flat_freq f fun k hk => (both k hk).1,flat_freq g fun k hk => (both k hk).2⟩

end NutDensity
end
end

section
/-! The actual graph on x+1 labels over two cyclic coordinates. -/
noncomputable section
open NutBlocks NutInc Finset Classical
namespace NutDensity

@[ext] structure Slopes (r : ℕ) where
  t : ℕ
  b : ℕ
  ht : small r t
  hb : small r b

abbrev Vert (q r x : ℕ) := NutBlocks.V (Ix q r) (Fin x) Unit

variable {q r x t : ℕ} [NeZero q] [NeZero r]

theorem card_vert (q r x : ℕ) [NeZero q] [NeZero r] :
    Fintype.card (Vert q r x) = (x+1)*q*r := by
  simp only [Vert,NutBlocks.V,Ix,Fintype.card_sum,Fintype.card_prod,ZMod.card,Fintype.card_fin,
    Fintype.card_unit]
  ring

omit [NeZero r] in
theorem small.one (ht : small r t) : small r 1 := by
  unfold small at *
  omega

omit [NeZero r] in
theorem small.val (ht : small r t) : (t : ZMod r).val = t := by
  have a := ht.2
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]

omit [NeZero r] in
theorem small.ne (ht : small r t) : (t : ZMod r) ≠ 0 := by
  intro e
  have h := ht.val
  rw [e,ZMod.val_zero] at h
  exact ht.1.ne h

theorem small.anti (ht : small r t) : (t : ZMod r) ≠ -t := by
  intro e
  have z := congrArg ZMod.val e
  let : NeZero (t : ZMod r) := ⟨ht.ne⟩
  rw [ht.val,ZMod.val_neg_of_ne_zero,ht.val] at z
  have h := ht.2
  omega

theorem small.unique {u : ℕ} (ht : small r t) (hu : small r u)
    (g : (t:ZMod r) = u ∨ (t:ZMod r) = -u) : t=u := by
  rcases g with g|g
  · exact ht.val.symm.trans ((congrArg ZMod.val g).trans hu.val)
  have z := congrArg ZMod.val g
  let : NeZero (u : ZMod r) := ⟨hu.ne⟩
  rw [ht.val,ZMod.val_neg_of_ne_zero,hu.val] at z
  have a := ht.2
  have b := hu.2
  omega

def jump (t : ℕ) (a b : ZMod r) : Prop := b=a+t ∨ b=a-t

omit [NeZero r] in
theorem jump_sym {a b : ZMod r} (e : jump t a b) : jump t b a := by
  rcases e with rfl|rfl
  · exact .inr (add_sub_cancel_right ..).symm
  · exact .inl (sub_add_cancel ..).symm

theorem jump_row (ht : small r t) (f : ZMod r → ℝ) (a : ZMod r) :
    row (jump t) f a = f (a+t) + f (a-t) := by
  have ne : a+t ≠ a-t := by rw [sub_eq_add_neg]; exact fun h => ht.anti (add_left_cancel h)
  rw [row]
  trans ∑ y, ((if y=a+t then f y else 0) + (if y=a-t then f y else 0))
  · apply sum_congr rfl
    intro y _
    by_cases e : y=a+t <;> by_cases g : y=a-t <;> simp_all [jump]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
  simp

variable (F : Frame q x) (P : Slopes r)

def graphData : Board (Ix q r) (Fin x) Unit where
  L := times (times (torus F.S) (jump P.t)) Eq
  R := times (times Eq (jump 1)) Eq
  C := fun a b => a.1.1=b.1.1 ∧ jump P.b a.1.2 b.1.2
  ls := fun h => ⟨⟨F.good.sym h.1.1,jump_sym h.1.2⟩,h.2.symm⟩
  rs := fun h => ⟨⟨h.1.1.symm,jump_sym h.1.2⟩,h.2.symm⟩
  li := fun _ h => F.nozero (by simpa only [torus,sub_self] using h.1.1)
  ri := by
    intro a h
    have k := P.ht.one.ne
    rcases h.1.2 with e|e
    · exact k (add_left_cancel (e.symm.trans (add_zero _).symm))
    · exact k (sub_eq_self.mp e.symm)

abbrev net := (graphData F P).graph

def left (i : Ix q r) (a : Fin x) : Vert q r x := .inl (i,a)
def right (i : Ix q r) : Vert q r x := .inr (i,())

end NutDensity
end
end

section
/-! Computing adjacency rows before and after reduction to the index set. -/
noncomputable section
open NutInc Finset Classical
namespace NutDensity

variable {q r x t : ℕ} [NeZero q] [NeZero r] (F : Frame q x) (P : Slopes r)

omit [NeZero r] in
theorem layers_row [Fact q.Prime] (t : ℕ) (f : Ix q r → ℝ) (i : ZMod q) (z : ZMod r) :
    layers F.S t f (i,z) =
      row (torus F.S) (fun j => f (j,z+t) + f (j,z-t)) i := by
  rw [torusRow]
  change (∑ u ∈ F.S, (f (i+u,z+(t : ZMod r)) + f (i-u,z-(t : ZMod r)))) =
    ∑ u ∈ F.S, (f (u+i,z+(t : ZMod r)) + f (u+i,z-(t : ZMod r)))
  rw [sum_add_distrib,sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun a _ => by rw [add_comm i a]) ?_
  refine sum_bij (fun u _ => -u) (fun u hu => F.neg u hu) (fun _ _ _ _ h => neg_injective h)
    (fun u hu => ⟨-u,F.neg _ hu,neg_neg _⟩) (fun u _ => ?_)
  rw [sub_eq_add_neg,add_comm i]

theorem layers_inj [Fact q.Prime] (o : Odd r) (t : ℕ) (f g : Ix q r → ℝ)
    (eq : ∀ i, layers F.S t f i = layers F.S t g i) : f=g := by
  have h (z : ZMod r) (i : ZMod q) :
      f (i,z+t)+f (i,z-t) = g (i,z+t)+g (i,z-t) :=
    eqRow F.good.inj (f:=fun j => f (j,z+t)+f (j,z-t))
      (g:=fun j => g (j,z+t)+g (j,z-t))
      (fun j => by rw [← layers_row,← layers_row,eq]) i
  funext v
  apply sub_eq_zero.mp
  apply pair_inj o (t:ZMod r) (fun w => f w-g w) _ v
  rintro ⟨i,z⟩
  change f (i+0,z+t)-g (i+0,z+t) + (f (i-0,z-t)-g (i-0,z-t)) = 0
  rw [add_zero,sub_zero]
  linarith [h z i]

theorem index_row (ht : small r t) (f : Ix q r → ℝ) (v : Ix q r) :
    row (times Eq (jump t)) f v = pair (0,t) f v := by
  obtain ⟨i,z⟩ := v
  rw [prodRow]
  simp only [jump_row ht]
  change row Eq _ i = f (i+0,z+t) + f (i-0,z-t)
  simp [row]

theorem main_row [Fact q.Prime] (ht : small r t) (f : Ix q r → ℝ) (v : Ix q r) :
    row (times (torus F.S) (jump t)) f v = layers F.S t f v := by
  obtain ⟨i,z⟩ := v
  rw [prodRow,layers_row]
  simp_rw [jump_row ht]

theorem left_row [Fact q.Prime] (w : Vert q r x → ℝ) (v : Ix q r) (a : Fin x) :
    row (net F P).Adj w (left v a) =
      layers F.S P.t (fun j => w (left j a)) v +
      pair (0,P.b) (fun j => w (right j)) v := by
  rw [row,Fintype.sum_sum_type]
  change row (times (times (torus F.S) (jump P.t)) Eq) (fun p => w (.inl p)) (v,a) +
    ∑ p : Ix q r × Unit, (@ite ℝ (v.1=p.1.1 ∧ jump P.b v.2 p.1.2) (propDecidable _) (w (.inr p)) 0) = _
  rw [prodRow,← main_row F P.ht,← index_row P.hb,Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [row,sum_ite_eq,mem_univ,ite_true,left]
  · simp only [Fintype.sum_unique,row,times,right]
    rfl

theorem right_row (w : Vert q r x → ℝ) (v : Ix q r) :
    row (net F P).Adj w (right v) =
      pair (0,1) (fun j => w (right j)) v +
      pair (0,P.b) (fun j => ∑ a : Fin x, w (left j a)) v := by
  rw [row,Fintype.sum_sum_type,add_comm]
  change row (times (times Eq (jump 1)) Eq) (fun p => w (.inr p)) (v,()) +
    ∑ p : Ix q r × Fin x, (@ite ℝ (p.1.1=v.1 ∧ jump P.b p.1.2 v.2) (propDecidable _) (w (.inl p)) 0) = _
  rw [prodRow,index_row P.ht.one,Nat.cast_one,← index_row P.hb,Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [row,Fintype.sum_unique,ite_true,right]
  · unfold row
    apply sum_congr rfl
    intro j _
    have e : j.1=v.1 ∧ jump P.b j.2 v.2 ↔ times Eq (jump P.b) v j :=
      and_congr eq_comm ⟨jump_sym,jump_sym⟩
    by_cases h : times Eq (jump P.b) v j
    · simp only [ite_eq_left h,ite_eq_left (e.mpr h),left]
    · simp only [ite_eq_right h,ite_eq_right (mt e.mp h),sum_const_zero]

def stack (f g : Ix q r → ℝ) : Vert q r x → ℝ
  | .inl v => f v.1
  | .inr v => g v.1

theorem stack_right (f g : Ix q r → ℝ) (v : Ix q r) :
    row (net F P).Adj (stack f g) (right v) =
      pair (0,1) g v + x * pair (0,P.b) f v := by
  rw [right_row]
  simp only [right,left,stack,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pair,mul_add]

end NutDensity
end
end

section
/-! Nullity one and exact degree on the uncollapsed graph. -/
noncomputable section
open NutInc Nut19 NutBlocks Finset Classical
namespace NutDensity
variable {q r x : ℕ} [NeZero q] [NeZero r] (F : Frame q x) (P : Slopes r) [Fact q.Prime]

def kernelLine (q r x : ℕ) : Vert q r x → ℝ :=
  stack (fun _ => 1) (fun _ => -(x:ℝ))

theorem constant_left (v : Ix q r) (a : Fin x) (c d : ℝ) :
    row (net F P).Adj (stack (fun _ => c) (fun _ => d)) (left v a) =
      x * (c+c) + (d+d) := by
  rw [left_row]
  simp only [layers,pair,left,stack,right,sum_const,nsmul_eq_mul,F.size]

omit [Fact q.Prime] in
theorem constant_right (v : Ix q r) (c d : ℝ) :
    row (net F P).Adj (stack (fun _ => c) (fun _ => d)) (right v) =
      (d+d) + x * (c+c) := by
  rw [stack_right]
  rfl

theorem kernelLine_mem : InAdjKernel (net F P) (kernelLine q r x) := by
  rintro (⟨v,a⟩|⟨v,⟨⟩⟩)
  · exact (constant_left F P v a 1 (-x)).trans (by ring)
  · exact (constant_right F P v 1 (-x)).trans (by ring)

def regularDegree {W : Type} [Fintype W] (G : SimpleGraph W) (d : ℕ) : Prop :=
  ∀ v, count (G.Adj v) = d

theorem net_degree : regularDegree (net F P) (2*(x+1)) := by
  intro v
  have reg : row (net F P).Adj (stack (fun _ => 1) (fun _ => 1)) v = (2*(x+1):ℝ) := by
    rcases v with ⟨w,a⟩|⟨w,⟨⟩⟩
    · exact (constant_left F P w a 1 1).trans (by ring)
    · exact (constant_right F P w 1 1).trans (by ring)
  have line : (stack (fun _ => 1) (fun _ => 1) : Vert q r x → ℝ) = fun _ => 1 := by
    funext i
    cases i <;> rfl
  rw [line,row,count.cast,mul_one] at reg
  exact_mod_cast reg

theorem collapse (o : Odd r) (a : Fin x) (w : Vert q r x → ℝ) (h : InAdjKernel (net F P) w) :
    ∃ f g, w = stack f g := by
  let f := fun i => w (left i a)
  let g := fun i => w (right i)
  have u (v) (j) : layers F.S P.t (fun i => w (left i j)) v = -(pair (0,P.b) g v) :=
    eq_neg_of_add_eq_zero_left ((left_row F P w v j).symm.trans (h _))
  refine ⟨f,g,?_⟩
  funext v
  rcases v with ⟨i,j⟩|⟨i,⟨⟩⟩
  · exact congrFun (layers_inj F o P.t (fun v => w (left v j)) f
      (fun k => (u k j).trans (u k a).symm)) i
  · rfl

theorem net_nut (oq : Odd q) (o : Odd r) (big : 3 ≤ x) (hs : safe r P.t P.b) :
    IsNut (net F P) := by
  have pos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  let a : Fin x := ⟨0,by omega⟩
  refine ⟨⟨right 0⟩,kernelLine q r x,?_,fun w => ⟨fun h => ?_,?_⟩⟩
  · rintro (u|v)
    · exact one_ne_zero
    · exact neg_ne_zero.mpr pos.ne'
  · obtain ⟨f,g,rfl⟩ := collapse F P o a w h
    have l (v : Ix q r) : layers F.S P.t f v + pair (0,P.b) g v = 0 :=
      (left_row F P (stack f g) v a).symm.trans (h _)
    have u (v : Ix q r) :
        pair (0,1) g v + (F.S.card:ℝ)*pair (0,P.b) f v = 0 := by
      rw [F.size]
      exact (stack_right F P f g v).symm.trans (h _)
    obtain ⟨p,z⟩ := constant_modes oq o (by rwa [F.size]) P.ht.1 P.hb.1 hs f g l u
    have eg : g 0 = f 0 * -(x:ℝ) := by
      have e := u 0
      simp only [pair,p,z,F.size] at e
      linarith
    refine ⟨f 0,?_⟩
    rintro (⟨i,j⟩|⟨i,⟨⟩⟩)
    · exact (p i).trans (mul_one _).symm
    · exact (z i).trans eg
  · rintro ⟨c,h⟩ i
    change row (net F P).Adj w i = 0
    rw [funext h,row]
    simp only [← mul_ite_zero,← mul_sum]
    exact mul_eq_zero_of_right c (kernelLine_mem F P i)

end NutDensity
end
end

section
/-! Two equal-sized cosets with independent signed supports. -/
noncomputable section
open Finset
namespace NutDensity.Lift

structure Cosets (w B : ℕ) where
  U : Finset (ZMod w)
  V : Finset (ZMod w)
  size : U.card=B
  sizeV : V.card=B
  one : 1∈U
  avoid : 1∉signed V
  act : ∀ T, T=U ∨ T=V → ∀ u∈T, ∀ v∈T, ∃ a : ZMod w, a≠0 ∧ a*u=v ∧
    (∀ z, a*z∈U ↔ z∈U) ∧ (∀ z, a*z∈V ↔ z∈V)

variable {w B : ℕ}

theorem Cosets.positive (C : Cosets w B) : 0<B :=
  (card_pos.mpr ⟨1,C.one⟩).trans_eq C.size

variable [Fact w.Prime]

theorem make_cosets (pos : 0<B) (big : 8*B^2<w) (dv : B ∣ w-1) :
    Nonempty (Cosets w B) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod w)ˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card] at hg
  let a := g^(orderOf g/B)
  have ord : orderOf a=B :=
    orderOf_pow_orderOf_div (orderOf_pos g).ne' (hg.symm ▸ dv)
  let H := Subgroup.zpowers a
  let e : H ↪ ZMod w := ⟨fun x => x.val.val,fun _ _ m => Subtype.ext (Units.ext m)⟩
  let U := univ.map e
  have n : U.card=B := by
    unfold U; rw [card_map,card_univ]
    exact Fintype.card_zpowers.trans ord
  have small : (insert 0 (signed U)).card < (univ : Finset (ZMod w)).card := by
    rw [card_univ,ZMod.card]
    refine (card_insert_le ..).trans_lt ?_
    nlinarith [signed_card U]
  obtain ⟨l,_,left⟩ := exists_mem_notMem_of_card_lt_card small
  have ln : l ≠ 0 := fun h => left (mem_insert.mpr (.inl h))
  have av : l ∉ signed U := fun h => left (mem_insert_of_mem h)
  let f : H ↪ ZMod w := ⟨fun x => l*e x,fun _ _ m => e.injective (mul_left_cancel₀ ln m)⟩
  let V := univ.map f
  have mul (x y : H) : e (x*y)=e x*e y := rfl
  have nz (x : H) : e x≠0 := x.val.ne_zero
  have undo (x : H) : f x*e x⁻¹=l := by
    change l*e x*e x⁻¹=_
    rw [mul_assoc,← mul,mul_inv_cancel]
    exact mul_one _
  have avoid : 1∉signed V := by
    intro h
    apply av
    rcases mem_union.mp h with v|v
    · obtain ⟨x,_,hx⟩ := mem_map.mp v
      exact mem_union_left _ (mem_map.mpr ⟨x⁻¹,mem_univ _,by rw [← undo x,hx,one_mul]⟩)
    obtain ⟨y,hy,e'⟩ := mem_image.mp v
    obtain ⟨x,_,rfl⟩ := mem_map.mp hy
    have eq : f x= -1 := neg_eq_iff_eq_neg.mp e'
    exact mem_union_right _ (mem_image.mpr
      ⟨e x⁻¹,mem_map.mpr ⟨_,mem_univ _,rfl⟩,by rw [← undo x,eq,neg_one_mul]⟩)
  refine ⟨U,V,n,by unfold V; rw [card_map,card_univ]; exact Fintype.card_zpowers.trans ord,
    mem_map.mpr ⟨1,mem_univ _,rfl⟩,avoid,?_⟩
  have move (x y : H) : e (y*x⁻¹)*e x=e y := by rw [← mul,inv_mul_cancel_right]
  have m (c x : H) : e c*f x=f (c*x) := by
    change e c*(l*e x)=l*e (c*x)
    rw [mul,mul_left_comm]
  have keep (c : H) (h : H ↪ ZMod w) (act : ∀ i, e c*h i=h (c*i)) (z : ZMod w) :
      e c*z∈univ.map h ↔ z∈univ.map h := by
    constructor
    · intro hz
      obtain ⟨i,_,hi⟩ := mem_map.mp hz
      refine mem_map.mpr ⟨c⁻¹*i,mem_univ _,mul_left_cancel₀ (nz c) ?_⟩
      rw [act,mul_inv_cancel_left,hi]
    intro hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨c*i,mem_univ _,(act i).symm⟩
  rintro T (rfl|rfl) _ hx _ hy <;>
    obtain ⟨x,_,rfl⟩ := mem_map.mp hx <;> obtain ⟨y,_,rfl⟩ := mem_map.mp hy <;>
    refine ⟨e (y*x⁻¹),nz _,?_,keep _ e (fun _ => rfl),keep _ f (m _)⟩
  · exact move ..
  rw [m,inv_mul_cancel_right]

end NutDensity.Lift
end
end

section
/-! A supported null vector whenever a common exceptional prime occurs. -/
noncomputable section
open NutInc Nut19 Finset Classical
namespace NutDensity
variable {q r x p t : ℕ} [NeZero q] [NeZero r] (F : Frame q x) (P : Slopes r)

theorem echo_mod (ht : 0 < t) (e : echo p t) : (t:ZMod p) = 1 ∨ (t:ZMod p) = -1 := by
  rcases e with e|e
  · have g := (ZMod.natCast_eq_zero_iff _ p).mpr e
    rw [Nat.cast_sub ht,Nat.cast_one,sub_eq_zero] at g
    exact .inl g
  · have g := (ZMod.natCast_eq_zero_iff _ p).mpr e
    rw [Nat.cast_add,Nat.cast_one,add_eq_zero_iff_eq_neg] at g
    exact .inr g

omit [NeZero q] [NeZero r] in
theorem phase_steps (π : ZMod r →+* ZMod p) (u : ZMod p → ℝ)
    (a : ZMod q) (t : ZMod r) (ht : π t = 1 ∨ π t = -1) (v : Ix q r) :
    pair (a,t) (fun j => u (π j.2)) v = u (π v.2 + 1) + u (π v.2 - 1) := by
  rw [pair,Prod.snd_add,Prod.snd_sub,map_add,map_sub]
  rcases ht with ht|ht
  · rw [ht]
  · rw [ht,sub_neg_eq_add,← sub_eq_add_neg,add_comm]

theorem bad_vector [Fact q.Prime] (d : p ∣ r)
    (a : echo p P.t) (b : echo p P.b) (u : ZMod p → ℝ) :
    InAdjKernel (net F P)
      (stack (fun j => u (ZMod.castHom d (ZMod p) j.2))
        (fun j => -(x:ℝ) * u (ZMod.castHom d (ZMod p) j.2))) := by
  let π := ZMod.castHom d (ZMod p)
  have h (t : ℕ) (ht : 0 < t) (e : echo p t) : π t = 1 ∨ π t = -1 := by
    rw [map_natCast]
    exact echo_mod ht e
  have ea := h _ P.ht.1 a
  have eb := h _ P.hb.1 b
  let y := fun i => -(x:ℝ)*u i
  let f := fun j : Ix q r => u (π j.2)
  let g := fun j : Ix q r => y (π j.2)
  rintro (⟨v,i⟩|⟨v,⟨⟩⟩)
  · change row (net F P).Adj (stack f g) (left v i) = 0
    rw [left_row]
    change layers F.S P.t f v + pair (0,P.b) g v = 0
    unfold layers f g
    simp_rw [phase_steps π u _ _ ea,phase_steps π y _ _ eb]
    rw [sum_const,nsmul_eq_mul,F.size]
    unfold y
    ring
  · change row (net F P).Adj (stack f g) (right v) = 0
    rw [stack_right]
    unfold f g
    rw [phase_steps π y _ _ (Or.inl (map_one π)),phase_steps π u _ _ eb]
    unfold y
    ring

theorem safe_of_nut [Fact q.Prime] (pos : 0 < x) (h : IsNut (net F P)) :
    safe r P.t P.b := by
  intro p hp d a b
  let : Fact p.Prime := ⟨hp⟩
  let i : Fin x := ⟨0,pos⟩
  let u := fun j : ZMod p => if j=0 then (1:ℝ) else 0
  obtain ⟨_,w,nz,span⟩ := h
  obtain ⟨c,e⟩ := (span _).mp (bad_vector F P d a b u)
  have h₀ := e (left (0,0) i)
  have h₁ := e (left (0,1) i)
  simp only [left,stack,map_zero,map_one,u,ite_true,one_ne_zero,ite_false] at h₀ h₁
  have z := (mul_eq_zero.mp h₁.symm).resolve_right (nz _)
  rw [z,zero_mul] at h₀
  exact one_ne_zero h₀

theorem exact_test [Fact q.Prime] (oq : Odd q) (o : Odd r) (big : 3 ≤ x) :
    IsNut (net F P) ↔ safe r P.t P.b :=
  ⟨safe_of_nut F P (by omega),net_nut F P oq o big⟩

end NutDensity
end
end

section
/-! Transitivity on each kind of undirected edge, with the full-group conclusion. -/
noncomputable section
open NutBlocks NutInc Nut19
namespace NutDensity
variable {q r x t : ℕ} [NeZero q] [NeZero r] (F : Frame q x) (P : Slopes r)

omit [NeZero r] in
theorem line_map {a b c d : ZMod r} (u : jump t a b) (v : jump t c d) :
    ∃ s : Equiv.Perm (ZMod r), (∀ k : ℕ, preserves (jump k) s) ∧ s a = c ∧ s b = d := by
  let plus := Equiv.addLeft (c-a)
  let flip := (Equiv.neg (ZMod r)).trans (Equiv.addLeft (c+a))
  have f (k : ℕ) : preserves (jump k) plus := by
    intro i j
    change jump k (c-a+i) (c-a+j) ↔ _
    simp only [jump,add_assoc,add_sub_assoc,add_right_inj]
  have g (k : ℕ) : preserves (jump k) flip := by
    intro i j
    change jump k (c+a+ -i) (c+a+ -j) ↔ _
    simp only [jump,add_assoc,add_sub_assoc,add_right_inj,neg_add_eq_sub,neg_sub,
      neg_eq_iff_eq_neg,sub_neg_eq_add]
    constructor
    · rintro (h|h)
      · right; linear_combination h
      · left; linear_combination h
    · rintro (h|h)
      · right; linear_combination h
      · left; linear_combination h
  have a₁ : plus a = c := sub_add_cancel ..
  have a₂ : flip a = c := add_neg_cancel_right ..
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact ⟨plus,f,a₁,by change c-a+(a+t)=_; abel⟩
  · exact ⟨flip,g,a₂,by change c+a+ -(a+t)=_; abel⟩
  · exact ⟨flip,g,a₂,by change c+a+ -(a-t)=_; abel⟩
  · exact ⟨plus,f,a₁,by change c-a+(a-t)=_; abel⟩

omit [NeZero r] in
theorem coordinated {p : Equiv.Perm (ZMod q)} {s : Equiv.Perm (ZMod r)}
    (hp : preserves (torus F.S) p) (hs : ∀ k, preserves (jump k) s) (u : Equiv.Perm (Fin x)) :
    (graphData F P).Motion ((p.prodCongr s).prodCongr u,u)
      ((p.prodCongr s).prodCongr (Equiv.refl _),Equiv.refl _) :=
  ⟨fun _ => rfl,fun _ => rfl,
    fun _ _ => and_congr (and_congr (hp _ _) (hs _ _ _)) u.injective.eq_iff,
    fun _ _ => and_congr (and_congr p.injective.eq_iff (hs _ _ _)) Iff.rfl,
    fun _ _ => and_congr p.injective.eq_iff (hs _ _ _)⟩

omit [NeZero r] in
theorem pattern (hx : 0 < x) : (graphData F P).Pattern := by
  let a : Fin x := ⟨0,hx⟩
  obtain ⟨j,hj⟩ := F.good.neighbor 0
  refine ⟨⟨⟨((0,0),a),((j,0+P.t),a),⟨hj,.inl rfl⟩,rfl⟩,?_⟩,
    ⟨⟨((0,0),()),((0,0+↑(1:ℕ)),()),⟨rfl,.inl rfl⟩,rfl⟩,?_⟩,
    fun ⟨⟨i,z⟩,_⟩ => ⟨((i,z+P.b),()),rfl,.inl rfl⟩,
    fun ⟨⟨i,z⟩,_⟩ => ⟨((i,z-P.b),a),rfl,.inl (sub_add_cancel ..).symm⟩,?_⟩
  · rintro ⟨⟨i,z⟩,l⟩ ⟨⟨j,w⟩,m⟩ ⟨⟨k,r'⟩,b⟩ ⟨⟨v,c⟩,d⟩ h g
    obtain ⟨p,hp,pi,pj⟩ := F.good.act h.1.1 g.1.1
    obtain ⟨s,hs,si,sj⟩ := line_map h.1.2 g.1.2
    have u : l=m := h.2
    have z : b=d := g.2
    subst m d
    refine ⟨_,_,coordinated F P hp hs (Equiv.swap l b),Or.inl ⟨?_,?_⟩⟩
    · exact Prod.ext (Prod.ext pi si) (by simp)
    · exact Prod.ext (Prod.ext pj sj) (by simp)
  · rintro ⟨⟨i,z⟩,⟨⟩⟩ ⟨⟨j,w⟩,⟨⟩⟩ ⟨⟨k,r'⟩,⟨⟩⟩ ⟨⟨v,c⟩,⟨⟩⟩ h g
    obtain ⟨p,hp,pi⟩ := F.good.trans i k
    obtain ⟨s,hs,si,sj⟩ := line_map h.1.2 g.1.2
    have e : i=j := h.1.1
    have d : k=v := g.1.1
    subst j v
    exact ⟨_,_,(coordinated F P hp hs (Equiv.refl _)).rev,
      Or.inl ⟨Prod.ext (Prod.ext pi si) rfl,Prod.ext (Prod.ext pi sj) rfl⟩⟩
  · rintro ⟨⟨i,z⟩,l⟩ ⟨⟨j,w⟩,⟨⟩⟩ ⟨⟨k,r'⟩,b⟩ ⟨⟨v,c⟩,⟨⟩⟩ h g
    obtain ⟨p,hp,pi⟩ := F.good.trans i k
    obtain ⟨s,hs,si,sj⟩ := line_map h.2 g.2
    have e : i=j := h.1
    have d : k=v := g.1
    subst j v
    exact ⟨_,_,coordinated F P hp hs (Equiv.swap l b),
      Prod.ext (Prod.ext pi si) (by simp), Prod.ext (Prod.ext pi sj) rfl⟩

theorem realized_frame [Fact q.Prime] (oq : Odd q) (o : Odd r) (e : Even x) (big : 3 ≤ x)
    (hs : safe r P.t P.b) :
    IsNut (net F P) ∧ HasVertexOrbits (net F P) 2 ∧ HasEdgeOrbits (net F P) 3 ∧
      regularDegree (net F P) (2*(x+1)) := by
  have h := net_nut F P oq o big hs
  have odd : Odd (Fintype.card (Vert q r x)) := by
    rw [card_vert]
    exact (e.add_one.mul oq).mul o
  have w := (pattern F P (by omega)).witness odd h
  exact ⟨h,w.2.2.1,w.2.2.2,net_degree F P⟩

end NutDensity
end
end

section
/-! Normalize a putative isomorphism on one of the right-hand cycles. -/
noncomputable section
open NutInc Nut19 NutBlocks Classical
namespace NutDensity
variable {q r x : ℕ} [NeZero q] [NeZero r] {F : Frame q x} {P Q : Slopes r}

abbrev Iso (F : Frame q x) (P Q : Slopes r) := net F P ≃g net F Q

variable [Fact q.Prime]
theorem profile_iso (big : 3 ≤ x) (h : IsNut (net F P)) (e : Iso F P Q) :
    ∀ v, kernelLine q r x (e v) = kernelLine q r x v := by
  obtain ⟨_,w,_,span⟩ := h
  let u := kernelLine q r x
  have m : InAdjKernel (net F P) (fun v => u (e v)) := by
    intro i
    refine Eq.trans ?_ (kernelLine_mem F Q (e i))
    exact Fintype.sum_equiv e.toEquiv _ _ fun j => by
      change (if (net F P).Adj i j then u (e j) else 0) =
        if (net F Q).Adj (e i) (e j) then u (e j) else 0
      simp only [e.map_rel_iff]
  obtain ⟨a,h₁⟩ := (span _).mp (kernelLine_mem F P)
  obtain ⟨d,h₂⟩ := (span _).mp m
  let i : Fin x := ⟨0,by omega⟩
  have le : (3:ℝ) ≤ x := by exact_mod_cast big
  have nz : a ≠ 0 := by
    have g : 1 = a*w (left 0 i) := h₁ (left 0 i)
    intro z
    rw [z,zero_mul] at g
    exact one_ne_zero g
  have l (v) : u (e v) = d/a * u v := by
    change u (e v) = d/a * kernelLine q r x v
    rw [h₁,h₂,← mul_assoc,div_mul_cancel₀ _ nz]
  have fix : d/a = 1 := by
    have c : u (e (left 0 i)) = d/a*1 := l _
    have g : u (e (right 0)) = d/a* -(x:ℝ) := l _
    rw [mul_one] at c
    generalize e (left 0 i) = v at c
    generalize e (right 0) = y at g
    rcases v with v|v
    · exact c.symm
    · change -(x:ℝ) = d/a at c
      rw [← c] at g
      rcases y with y|y
      · change (1:ℝ) = _ at g
        nlinarith
      · change -(x:ℝ) = _ at g
        nlinarith
  intro v
  exact (l v).trans (by rw [fix,one_mul])

theorem right_image (big : 3 ≤ x) (h : IsNut (net F P)) (e : Iso F P Q) (z : Ix q r) :
    ∃ j, e (right z) = right j := by
  have g := profile_iso big h e (right z)
  generalize e (right z) = w at g ⊢
  rcases w with a|⟨j,⟨⟩⟩
  · change (1:ℝ) = -(x:ℝ) at g
    linarith [Nat.cast_nonneg (α:=ℝ) x]
  exact ⟨j,rfl⟩

theorem left_image (big : 3 ≤ x) (h : IsNut (net F P)) (e : Iso F P Q)
    (z : Ix q r) (a : Fin x) : ∃ j b, e (left z a) = left j b := by
  have g := profile_iso big h e (left z a)
  generalize e (left z a) = w at g ⊢
  rcases w with ⟨j,b⟩|w
  · exact ⟨j,b,rfl⟩
  change -(x:ℝ) = 1 at g
  linarith [Nat.cast_nonneg (α:=ℝ) x]

omit [NeZero r] in
theorem next_edge (F : Frame q x) (P : Slopes r) (w : ZMod r) :
    (net F P).Adj (right (0,w)) (right (0,w+1)) :=
  ⟨⟨rfl,Or.inl (by rw [Nat.cast_one])⟩,rfl⟩

theorem fix_two (big : 3 ≤ x) (h : IsNut (net F P)) (e : Iso F P Q) :
    ∃ f : Iso F P Q, f (right (0,0)) = right (0,0) ∧ f (right (0,1)) = right (0,1) := by
  obtain ⟨⟨i,u⟩,hu⟩ := right_image big h e (0,0)
  obtain ⟨⟨j,v⟩,hv⟩ := right_image big h e (0,1)
  have a := e.map_rel_iff.mpr (next_edge F P 0)
  rw [zero_add,hu,hv] at a
  have ij : i=j := a.1.1
  subst j
  obtain ⟨p,hp,pi⟩ := F.good.trans i 0
  obtain ⟨s,hs,su,sv⟩ := line_map (show jump 1 u v from a.1.2)
    (show jump 1 0 1 from .inl (by simp))
  let m := (coordinated F Q hp hs (Equiv.refl _)).iso
  refine ⟨e.trans m,?_,?_⟩
  · change m (e _) = _
    rw [hu]
    exact congrArg (right (x:=x)) (Prod.ext pi su)
  · change m (e _) = _
    rw [hv]
    exact congrArg (right (x:=x)) (Prod.ext pi sv)

theorem fix_right (big : 3 ≤ x) (h : IsNut (net F P)) (e : Iso F P Q) :
    ∃ f : Iso F P Q, ∀ z, f (right (0,z)) = right (0,z) := by
  obtain ⟨f,f₀,f₁⟩ := fix_two big h e
  have aux (n : ℕ) : f (right (0,n)) = right (0,n) ∧
      f (right (0,(n:ZMod r)+1)) = right (0,(n:ZMod r)+1) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_add] using And.intro f₀ f₁
    | succ n ih =>
      rw [Nat.cast_succ]
      refine ⟨ih.2,?_⟩
      obtain ⟨⟨i,z⟩,v⟩ := right_image big h f (0,(n:ZMod r)+1+1)
      have a := f.map_rel_iff.mpr (next_edge F P ((n:ZMod r)+1))
      rw [ih.2,v] at a
      have e₁ : (0:ZMod q) = i := a.1.1
      subst i
      have e₂ : jump 1 ((n:ZMod r)+1) z := a.1.2
      simp only [jump,Nat.cast_one,add_sub_cancel_right] at e₂
      rcases e₂ with z'|z'
      · rw [v,z']
      rw [z',← ih.1] at v
      have u : ((n:ZMod r)+1)+1=n := congrArg (fun w : Ix q r × Unit => w.1.2)
        (Sum.inr.inj (f.injective v))
      have z0 : (1:ZMod r) = -1 := eq_neg_of_add_eq_zero_left
        (add_left_cancel ((add_assoc _ _ _).symm.trans (u.trans (add_zero _).symm)))
      apply False.elim
      exact P.ht.one.anti (by simpa only [Nat.cast_one] using z0)
  exact ⟨f,fun z => by simpa only [ZMod.natCast_zmod_val] using (aux z.val).1⟩

end NutDensity
end
end

section
noncomputable section
namespace NutDensity
variable {q r x t u : ℕ} [NeZero q] [NeZero r]

theorem midpoint (o : Odd r) (ht : small r t) (hu : small r u) {z w : ZMod r}
    (p : jump u w (z+t)) (m : jump u w (z-t)) :
    w=z ∧ t=u := by
  have k : IsUnit (2:ZMod r) := by
    simpa using (ZMod.isUnit_iff_coprime 2 r).mpr (Nat.coprime_two_left.mpr o)
  have ne : z+t ≠ z-t := by rw [sub_eq_add_neg]; exact fun h => ht.anti (add_left_cancel h)
  have sum : 2*w=2*z := by
    rcases p with a|a <;> rcases m with b|b
    · exact (ne (a.trans b.symm)).elim
    · linear_combination -a - b
    · linear_combination -a - b
    · exact (ne (a.trans b.symm)).elim
  have h := k.mul_left_cancel sum
  subst w
  refine ⟨rfl,ht.unique hu ?_⟩
  rcases p with a|a
  · exact .inl (add_left_cancel a)
  rw [sub_eq_add_neg] at a
  exact .inr (add_left_cancel a)

variable {F : Frame q x} {P Q : Slopes r} [Fact q.Prime]

theorem centres (big : 3 ≤ x) (o : Odd r) (h : Nut19.IsNut (net F P))
    (f : Iso F P Q) (fix : ∀ z, f (right (0,z)) = right (0,z))
    (z : ZMod r) (a : Fin x) :
    P.b = Q.b ∧ ∃ a', f (left (0,z) a) = left (0,z) a' := by
  obtain ⟨⟨j,w⟩,a',e⟩ := left_image big h f (0,z) a
  have p := f.map_rel_iff.mpr
    (show (net F P).Adj (left (0,z) a) (right (0,z+P.b)) from ⟨rfl,Or.inl rfl⟩)
  have m := f.map_rel_iff.mpr
    (show (net F P).Adj (left (0,z) a) (right (0,z-P.b)) from ⟨rfl,Or.inr rfl⟩)
  rw [e,fix] at p m
  obtain ⟨c,d⟩ := midpoint (w:=w) (z:=z) o P.hb Q.hb p.2 m.2
  have j₀ : j=0 := p.1
  subst w j
  exact ⟨d,a',e⟩

/-- The two slopes can be read off even if labels, index coordinates and
the distinguished subgroup are forgotten. -/
theorem rigid (big : 3 ≤ x) (o : Odd r) (h : Nut19.IsNut (net F P)) (e : Iso F P Q) :
    P=Q := by
  obtain ⟨f,fix⟩ := fix_right big h e
  let a : Fin x := ⟨0,by omega⟩
  obtain ⟨hb,ap,cp⟩ := centres big o h f fix (0+P.t) a
  obtain ⟨_,am,cm⟩ := centres big o h f fix (0-P.t) a
  obtain ⟨⟨j,w⟩,b,d⟩ := left_image big h f (1,0) a
  have edge : NutInc.torus F.S 1 0 := by
    unfold NutInc.torus
    rw [zero_sub]
    exact F.neg _ F.one
  have p := f.map_rel_iff.mpr
    (show (net F P).Adj (left (1,0) a) (left (0,0+P.t) a) from ⟨⟨edge,Or.inl rfl⟩,rfl⟩)
  have m := f.map_rel_iff.mpr
    (show (net F P).Adj (left (1,0) a) (left (0,0-P.t) a) from ⟨⟨edge,Or.inr rfl⟩,rfl⟩)
  rw [d,cp] at p
  rw [d,cm] at m
  exact Slopes.ext (midpoint (w:=w) (z:=0) o P.ht Q.ht p.1.2 m.1.2).2 hb

end NutDensity
end
end

section
/-! A diagonal construction would make every component of the cross
graph complete bipartite. The obstruction uses the full group. -/
noncomputable section
open Nut19 NutBlocks
namespace NutDensity

def diagonal {W : Type} (G : SimpleGraph W) : Prop :=
  ∃ (I : Type) (index : W → I) (side : W → Fin 2),
    (∀ v w, side v=side w → ∃ f : G ≃g G, f v = w) ∧
    (∀ v w, side v ≠ side w → (G.Adj v w ↔ index v = index w))
end NutDensity
end
end
