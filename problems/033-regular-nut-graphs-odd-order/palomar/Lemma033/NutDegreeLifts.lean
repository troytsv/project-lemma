module

public import Lemma033.NutDegreeSlopes

@[expose] public section

section
noncomputable section
open NutInc NutBlocks Finset Classical
namespace NutDensity.Lift

abbrev Index (q r w : ℕ) := ZMod q × Ix r w
abbrev Vertex (q r w x : ℕ) := NutBlocks.V (Index q r w) (Fin x) Unit

variable {q r w x B t : ℕ}

def walk (T : Finset (ZMod w)) (t : ℕ) (z y : Ix r w) :=
  ∃ a∈T, y=z+((t:ZMod r),a) ∨ y=z-((t:ZMod r),a)

theorem reverse {z y : Ix r w} {T : Finset (ZMod w)} (h : walk T t z y) :
    walk T t y z := by
  obtain ⟨u,m,rfl|rfl⟩ := h
  · exact ⟨_,m,.inr (add_sub_cancel_right ..).symm⟩
  · exact ⟨_,m,.inl (sub_add_cancel ..).symm⟩

theorem project {z y : Ix r w} {T : Finset (ZMod w)} (h : walk T t z y) :
    jump t z.1 y.1 := by
  obtain ⟨_,_,rfl|rfl⟩ := h
  · exact .inl rfl
  · exact .inr rfl

def moves {Y : Type} [AddCommMonoid Y] (T : Finset (ZMod w)) (t : ℕ)
    (f : Ix r w → Y) (v : Ix r w) := ∑ u∈T, (f (v+((t:ZMod r),u))+f (v-((t:ZMod r),u)))

variable [NeZero q] [NeZero w] [NeZero r]

theorem walk_sum {Y : Type} [AddCommMonoid Y] (T : Finset (ZMod w))
    (ht : small r t) (f : Ix r w → Y) (v : Ix r w) :
    (∑ y, if walk T t v y then f y else 0) = moves T t f v := by
  let p (a : ZMod w) := v+((t:ZMod r),a)
  let m (a : ZMod w) := v-((t:ZMod r),a)
  have eq : (univ.filter fun y => walk T t v y) = T.image p ∪ T.image m := by
    ext y
    rw [mem_filter]
    simp only [mem_univ,true_and,walk,mem_union,mem_image,p,m]
    constructor
    · rintro ⟨u,h,e|e⟩
      · exact .inl ⟨u,h,e.symm⟩
      · exact .inr ⟨u,h,e.symm⟩
    · rintro (⟨u,h,rfl⟩|⟨u,h,rfl⟩)
      · exact ⟨u,h,.inl rfl⟩
      · exact ⟨u,h,.inr rfl⟩
  have dis : Disjoint (T.image p) (T.image m) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    obtain ⟨b,_,e⟩ := mem_image.mp hy
    apply ht.anti
    exact congrArg Prod.fst (show ((t:ZMod r),a) = -((t:ZMod r),b) by
      apply add_left_cancel (a:=v); rw [←sub_eq_add_neg]; exact e.symm)
  have hp : Function.Injective p := fun _ _ h => congrArg Prod.snd (add_left_cancel h)
  have hm : Function.Injective m := fun _ _ h => congrArg Prod.snd (sub_right_inj.mp h)
  rw [←sum_filter,eq,sum_union dis,sum_image hp.injOn,sum_image hm.injOn,moves,sum_add_distrib]

theorem order (q r w x : ℕ) [NeZero q] [NeZero r] [NeZero w] :
    Fintype.card (Vertex q r w x) = (x+1)*q*w*r := by
  simp only [Vertex,NutBlocks.V,Index,Ix,Fintype.card_sum,Fintype.card_prod,ZMod.card,
    Fintype.card_fin,Fintype.card_unit]
  ring

variable (F : Frame q x) (C : Cosets w B) (P : Slopes r)

def board : Board (Index q r w) (Fin x) Unit where
  L := times (times (torus F.S) (walk C.U P.t)) Eq
  R := times (times Eq (walk C.U 1)) Eq
  C := fun a b => a.1.1=b.1.1 ∧ walk C.V P.b a.1.2 b.1.2
  ls := fun h => ⟨⟨F.good.sym h.1.1,reverse h.1.2⟩,h.2.symm⟩
  rs := fun h => ⟨⟨h.1.1.symm,reverse h.1.2⟩,h.2.symm⟩
  li := fun _ h => F.nozero (by simpa only [torus,sub_self] using h.1.1)
  ri := by
    intro a h
    have k := P.ht.one.ne
    rcases project h.1.2 with e|e
    · exact k (add_left_cancel (e.symm.trans (add_zero _).symm))
    · exact k (sub_eq_self.mp e.symm)

abbrev graph := (board F C P).graph

def L (v : Index q r w) (a : Fin x) : Vertex q r w x := .inl (v,a)
def R (v : Index q r w) : Vertex q r w x := .inr (v,())

def act (S : Finset (ZMod q)) (T : Finset (ZMod w)) (t : ℕ)
    (f : Index q r w → ℝ) (v : Index q r w) :=
  ∑ a∈S, moves T t (fun z => f (a+v.1,z)) v.2

def stack (f g : Index q r w → ℝ) : Vertex q r w x → ℝ
  | .inl v => f v.1
  | .inr v => g v.1

end NutDensity.Lift
end
end

section
noncomputable section
open NutInc NutBlocks
namespace NutDensity.Lift
variable {r w B t : ℕ} {C : Cosets w B}

def aligned (C : Cosets w B) (f : Equiv.Perm (Ix r w)) :=
  ∀ T, T=C.U ∨ T=C.V → ∀ t, preserves (walk T t) f

theorem aligned.trans {s g : Equiv.Perm (Ix r w)} (a : aligned C s) (b : aligned C g) :
    aligned C (s.trans g) :=
  fun T h t i j => (b T h t _ _).trans (a T h t i j)

theorem aligned.rev {g : Equiv.Perm (Ix r w)} (a : aligned C g) :
    aligned C g.symm := by
  intro T h t i j
  simpa only [Equiv.apply_symm_apply] using (a T h t (g.symm i) (g.symm j)).symm

theorem aligned.translation (C : Cosets w B) (a : Ix r w) : aligned C (Equiv.addLeft a) := by
  intro T _ t i j
  simp only [walk,Equiv.coe_addLeft,add_assoc,add_sub_assoc,add_right_inj]

theorem aligned.neg (C : Cosets w B) : aligned C (Equiv.neg (Ix r w)) := by
  intro T _ t i j
  change walk T t (-i) (-j) ↔ walk T t i j
  constructor
  · rintro ⟨u,m,e|e⟩
    · refine ⟨u,m,.inr ?_⟩; apply neg_injective; rw [e]; abel
    · refine ⟨u,m,.inl ?_⟩; apply neg_injective; rw [e]; abel
  · rintro ⟨u,m,rfl|rfl⟩
    · exact ⟨u,m,.inr (by abel)⟩
    · exact ⟨u,m,.inl (by abel)⟩

theorem normalize {T : Finset (ZMod w)} (C : Cosets w B) {z y : Ix r w} (h : walk T t z y) :
    ∃ u∈T, ∃ g : Equiv.Perm (Ix r w), aligned C g ∧ g z=0 ∧ g y=((t:ZMod r),u) := by
  obtain ⟨u,m,rfl|rfl⟩ := h
  · exact ⟨u,m,_,aligned.translation C (-z),by simp,by simp⟩
  · refine ⟨u,m,_,(aligned.translation C (-z)).trans (aligned.neg C),?_,?_⟩
    · change -(-z+z) = 0; simp
    · change -(-z+(z-((t:ZMod r),u)))=_; abel

variable [Fact w.Prime]

theorem dilation (s : ZMod w) (ne : s≠0)
    (a : ∀ z, s*z∈C.U ↔ z∈C.U) (b : ∀ z, s*z∈C.V ↔ z∈C.V) :
    aligned C ((Equiv.refl (ZMod r)).prodCongr (Equiv.mulLeft₀ s ne)) := by
  intro T h t i j
  have keep (u) : s*u∈T ↔ u∈T := by rcases h with rfl|rfl; exact a _; exact b _
  let f := (Equiv.refl (ZMod r)).prodCongr (Equiv.mulLeft₀ s ne)
  have p (u : ZMod w) : f (i+((t:ZMod r),u)) = f i+((t:ZMod r),s*u) :=
    Prod.ext rfl (mul_add ..)
  have m (u : ZMod w) : f (i-((t:ZMod r),u)) = f i-((t:ZMod r),s*u) :=
    Prod.ext rfl (mul_sub ..)
  constructor
  · rintro ⟨v,hv,e⟩
    obtain ⟨u,rfl⟩ := (Equiv.mulLeft₀ s ne).surjective v
    refine ⟨u,(keep u).mp hv,?_⟩
    exact e.imp (fun z => f.injective (z.trans (p u).symm)) (fun z => f.injective (z.trans (m u).symm))
  rintro ⟨u,hu,rfl|rfl⟩
  · exact ⟨s*u,(keep u).mpr hu,.inl (p u)⟩
  · exact ⟨s*u,(keep u).mpr hu,.inr (m u)⟩

theorem map_step {T : Finset (ZMod w)} (hT : T=C.U ∨ T=C.V) {a b d e : Ix r w}
    (h : walk T t a b) (k : walk T t d e) :
    ∃ s : Equiv.Perm (Ix r w), aligned C s ∧ s a=d ∧ s b=e := by
  obtain ⟨u,hu,f,hf,fa,fb⟩ := normalize C h
  obtain ⟨v,hv,g,hg,gd,ge⟩ := normalize C k
  obtain ⟨s,ns,x,p,y⟩ := C.act T hT u hu v hv
  refine ⟨_,(hf.trans (dilation s ns p y)).trans hg.rev,?_,?_⟩
  · apply g.injective
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply,fa,gd]
    exact Prod.ext rfl (mul_zero _)
  · apply g.injective
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply,fb,ge]
    exact Prod.ext rfl x

end NutDensity.Lift
end
end

section
/-! Translation and inversion for the full three-coordinate array. -/
noncomputable section
open Finset
namespace NutDensity.Lift
variable {q r w : ℕ} [NeZero q] [NeZero r] [NeZero w]

def chi (k v : Index q r w) := phase k.1 v.1 * wave k.2 v.2
def transform (k : Index q r w) (f : Index q r w → ℝ) :=
  ∑ v, chi k (-v) * (f v : ℂ)

theorem chi_add (k v y : Index q r w) : chi k (v+y)=chi k v * chi k y := by
  simp only [chi,Prod.fst_add,Prod.snd_add,phase_add,wave_add]; ring

theorem roots (a : ZMod q) :
    ∑ i, phase i a = if a=0 then (q:ℂ) else 0 := by
  split_ifs with e
  · simp [phase,e,ZMod.card]
  exact outside e

theorem orth (y : Index q r w) : ∑ k, chi k y =
    if y=0 then (q:ℂ)*((r:ℂ)*w) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [chi,← mul_sum,← sum_mul,orthogonal,roots]
  obtain ⟨i,z⟩ := y
  by_cases h : i=0 <;> by_cases g : z=0 <;> simp [Prod.ext_iff,h,g]

theorem inversion (f : Index q r w → ℝ) (y : Index q r w) :
    ∑ k, chi k y * transform k f = ((q:ℂ)*((r:ℂ)*w)) * (f y : ℂ) := by
  unfold transform
  simp_rw [mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc,← chi_add,← sum_mul,orth,add_neg_eq_zero]
  simp

theorem flat (f : Index q r w → ℝ) (h : ∀ k ≠ 0, transform k f=0) (v : Index q r w) :
    f v=f 0 := by
  have a (y) : (q:ℂ)*((r:ℂ)*w) * (f y : ℂ) = transform 0 f := by
    rw [← inversion,sum_eq_single 0]
    · simp [chi,wave]
    · intro k _ ne; rw [h _ ne,mul_zero]
    · simp
  have nz : (q:ℂ)*((r:ℂ)*w) ≠ 0 := mul_ne_zero (by exact_mod_cast NeZero.ne q)
    (mul_ne_zero (by exact_mod_cast NeZero.ne r) (by exact_mod_cast NeZero.ne w))
  exact Complex.ofReal_injective (mul_left_cancel₀ nz ((a v).trans (a 0).symm))

theorem transform_zero {f : Index q r w → ℝ} (h : ∀ x, f x=0) (k) :
    transform k f=0 := by simp [transform,h]

theorem transform_add (k : Index q r w) (f g : Index q r w → ℝ) :
    transform k (fun x => f x+g x) = transform k f+transform k g := by
  simp only [transform, Complex.ofReal_add,mul_add,sum_add_distrib]

theorem transform_mul (k : Index q r w) (f : Index q r w → ℝ) (a : ℝ) :
    transform k (fun x => a*f x) = a * transform k f := by
  simp only [transform, Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem transform_shift (k z : Index q r w) (f : Index q r w → ℝ) :
    transform k (fun x => f (x+z)) = chi k z * transform k f := by
  unfold transform
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight z)
  intro x
  rw [← mul_assoc,← chi_add]
  simp [add_comm x z]

theorem transform_sum {A : Type} (k : Index q r w) (S : Finset A)
    (f : A → Index q r w → ℝ) :
    transform k (fun v => ∑ a∈S, f a v)=∑ a∈S, transform k (f a) := by
  simp only [transform,Complex.ofReal_sum,mul_sum]
  rw [sum_comm]

theorem transform_act (k : Index q r w) (S : Finset (ZMod q)) (T : Finset (ZMod w))
    (t : ℕ) (f : Index q r w → ℝ) :
    transform k (act S T t f) =
      plain S k.1 * arc T (phase k.2.1 t) k.2.2 * transform k f := by
  have eq : act S T t f = fun v => ∑ a∈S, ∑ u∈T,
      (f (v+(a,((t:ZMod r),u))) + f (v+(a,-((t:ZMod r),u)))) := by
    funext v
    unfold act moves
    apply sum_congr rfl
    intro a _
    rw [add_comm a v.1]
    simp only [sub_eq_add_neg]
    rfl
  rw [eq,transform_sum,plain,sum_mul,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [transform_sum,arc,mul_sum,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [transform_add,transform_shift,transform_shift]
  simp only [chi,wave,Prod.fst_neg,Prod.snd_neg,phase_neg]
  ring

end NutDensity.Lift
end
end

section
noncomputable section
open NutInc Finset Classical
namespace NutDensity.Lift
variable {q r w x B t : ℕ} [NeZero q] [NeZero w] [NeZero r]

theorem main_row [Fact q.Prime] (S : Finset (ZMod q)) (T : Finset (ZMod w))
    (ht : small r t) (f : Index q r w → ℝ) (v : Index q r w) :
    row (times (torus S) (walk T t)) f v=act S T t f v := by
  obtain ⟨i,z⟩ := v
  rw [prodRow,torusRow]
  exact sum_congr rfl (fun _ _ => walk_sum T ht _ _)

theorem index_row (T : Finset (ZMod w)) (ht : small r t) (f : Index q r w → ℝ)
    (v : Index q r w) : row (times Eq (walk T t)) f v=act {0} T t f v := by
  obtain ⟨i,z⟩ := v
  rw [prodRow,act,sum_singleton,zero_add]
  change row Eq (fun j => row (walk T t) (fun y => f (j,y)) z) i = _
  have eq (j) : row (walk T t) (fun y => f (j,y)) z =
      moves T t (fun y => f (j,y)) z := walk_sum T ht _ _
  simp only [eq]
  simp [row]

variable (F : Frame q x) (C : Cosets w B) (P : Slopes r)

theorem left_row [Fact q.Prime] (y : Vertex q r w x → ℝ) (v : Index q r w) (a : Fin x) :
    row (graph F C P).Adj y (L v a) =
      act F.S C.U P.t (fun j => y (L j a)) v +
      act {0} C.V P.b (fun j => y (R j)) v := by
  rw [row,Fintype.sum_sum_type]
  change row (times (times (torus F.S) (walk C.U P.t)) Eq) (fun p => y (.inl p)) (v,a) +
    ∑ p : Index q r w × Unit, (@ite ℝ (v.1=p.1.1 ∧ walk C.V P.b v.2 p.1.2) (propDecidable _) (y (.inr p)) 0) = _
  rw [prodRow,main_row F.S C.U P.ht,← index_row C.V P.hb,Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [row,sum_ite_eq,mem_univ,ite_true,L]
  · simp only [Fintype.sum_unique,row,times,R]
    rfl

theorem right_row (y : Vertex q r w x → ℝ) (v : Index q r w) :
    row (graph F C P).Adj y (R v) =
      act {0} C.U 1 (fun j => y (R j)) v +
      act {0} C.V P.b (fun j => ∑ a : Fin x, y (L j a)) v := by
  rw [row,Fintype.sum_sum_type,add_comm]
  change row (times (times Eq (walk C.U 1)) Eq) (fun p => y (.inr p)) (v,()) +
    ∑ p : Index q r w × Fin x, (@ite ℝ (p.1.1=v.1 ∧ walk C.V P.b p.1.2 v.2) (propDecidable _) (y (.inl p)) 0) = _
  rw [prodRow,index_row C.U P.ht.one,← index_row C.V P.hb,Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [row,Fintype.sum_unique,ite_true,R]
  · unfold row
    apply sum_congr rfl
    intro j _
    have e : j.1=v.1 ∧ walk C.V P.b j.2 v.2 ↔ times Eq (walk C.V P.b) v j :=
      and_congr eq_comm ⟨reverse,reverse⟩
    by_cases h : times Eq (walk C.V P.b) v j
    · simp only [ite_eq_left h,ite_eq_left (e.mpr h),L]
    · simp only [ite_eq_right h,ite_eq_right (mt e.mp h),sum_const_zero]

theorem stack_right (f g : Index q r w → ℝ) (v : Index q r w) :
    row (graph F C P).Adj (stack f g) (R v) =
      act {0} C.U 1 g v + x * act {0} C.V P.b f v := by
  rw [right_row]
  simp only [R,L,stack,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,act,moves,mul_add,mul_sum]

end NutDensity.Lift
end
end

section
noncomputable section
open Nut19 NutInc NutBlocks Finset Classical
namespace NutDensity.Lift

structure Bounds (q r w x B : ℕ) : Prop where
  labels : 2≤x
  even : Even x
  room : x+1<q
  pos : 0<B
  large : 8*B^2<w
  odd : Odd r
  sep : Nat.Coprime q (r*w)
  cop : Nat.Coprime w r

variable {q r w B x : ℕ}
theorem Bounds.small (D : Bounds q r w x B) : 2*B<w := by
  nlinarith [D.pos,D.large]

variable [Fact q.Prime] [NeZero r] [Fact w.Prime]
variable (F : Frame q x) (C : Cosets w B) (P : Slopes r) (D : Bounds q r w x B)

theorem flat_zero (f : Index q r w → ℝ) (h : ∀ k, transform k f=0) (v : Index q r w) :
    f v=0 := by
  have e := inversion f v
  simp only [h,mul_zero,sum_const_zero] at e
  have nz : (q:ℂ)*((r:ℂ)*w) ≠ 0 := mul_ne_zero (by exact_mod_cast NeZero.ne q)
    (mul_ne_zero (by exact_mod_cast NeZero.ne r) (by exact_mod_cast NeZero.ne w))
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left nz)

include D

theorem recover (f g : Index q r w → ℝ) (eq : ∀ v, act F.S C.U P.t f v = act F.S C.U P.t g v) :
    f=g := by
  have z (k) : transform k f=transform k g := by
    have e := congrArg (transform k) (funext eq)
    rw [transform_act,transform_act] at e
    exact mul_left_cancel₀ (mul_ne_zero
      (plain_ne (by rw [F.size]; have := D.labels; omega) F.nozero k.1)
      (arc_ne (by rw [C.size]; exact D.pos) (by rw [C.size]; exact D.small)
        D.cop D.odd k.2.1 P.t k.2.2)) e
  have t (k) : transform k (fun v => f v-g v)=0 := by
    simp only [transform,Complex.ofReal_sub,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (z k)
  exact funext fun v => sub_eq_zero.mp (flat_zero _ t v)

theorem determinant (hs : safe r P.t P.b) (k : Index q r w)
    (h : plain F.S k.1 * arc C.U (phase k.2.1 P.t) k.2.2 * arc C.U (phase k.2.1 1) k.2.2 =
      (x:ℂ) * (arc C.V (phase k.2.1 P.b) k.2.2)^2) :
    k=0 := by
  obtain ⟨i,z,j⟩ := k
  rw [show (x:ℂ)=(F.S.card:ℂ) by rw [F.size]] at h
  have a := base_flat F.nozero (by rw [F.size]; exact D.room)
    (by rw [F.size]; have := D.labels; omega)
    (V:=C.V) (by rw [C.sizeV]; exact D.pos) (by rw [C.sizeV]; exact D.small)
    D.sep D.cop D.odd C.U P.t P.b z j i h
  subst i
  simp only [plain,phase_zero,sum_const,nsmul_eq_mul,mul_one,F.size,mul_assoc] at h
  have xp : (x:ℂ)≠0 := by exact_mod_cast (by have := D.labels; omega : x≠0)
  obtain ⟨u,v⟩ := nonresonance C.one (C.size.trans C.sizeV.symm) C.avoid
    (by rw [C.size]; exact D.large) D.cop D.odd P.ht.1 P.hb.1 hs z j (mul_left_cancel₀ xp h)
  subst z j
  rfl

theorem flat_arrays (hs : safe r P.t P.b) (f g : Index q r w → ℝ)
    (a : ∀ v, act F.S C.U P.t f v + act {0} C.V P.b g v = 0)
    (c : ∀ v, act {0} C.U 1 g v + x * act {0} C.V P.b f v = 0) :
    (∀ v, f v=f 0) ∧ (∀ v, g v=g 0) := by
  have z (k : Index q r w) (ne : k≠0) : transform k f=0 ∧ transform k g=0 := by
    have u := transform_zero a k
    have v := transform_zero c k
    have plain0 : plain {0} k.1=1 := by simp [plain,phase]
    rw [transform_add,transform_act,transform_act,plain0,one_mul] at u
    rw [transform_add,transform_act,transform_mul,transform_act,plain0,one_mul,one_mul,
      Complex.ofReal_natCast,Nat.cast_one] at v
    have m := sub_ne_zero.mpr (mt (determinant F C P D hs k) ne)
    have h : transform k f=0 := by
      apply mul_left_cancel₀ m
      linear_combination arc C.U (phase k.2.1 1) k.2.2 * u - arc C.V (phase k.2.1 P.b) k.2.2 * v
    have nz := arc_ne (T:=C.U) (by rw [C.size]; exact D.pos) (by rw [C.size]; exact D.small)
      D.cop D.odd k.2.1 1 k.2.2
    exact ⟨h,by simpa [h,nz] using v⟩
  exact ⟨flat f (fun k h => (z k h).1),flat g (fun k h => (z k h).2)⟩

end NutDensity.Lift
end
end

section
noncomputable section
open NutInc Nut19 NutBlocks Finset Classical
namespace NutDensity.Lift
variable {q r w x B : ℕ} [NeZero q] [NeZero r] [NeZero w]
variable (F : Frame q x) (C : Cosets w B) (P : Slopes r)

def profile (q r w x : ℕ) : Vertex q r w x → ℝ :=
  stack (fun _ => 1) (fun _ => -(x:ℝ))

theorem constant_right (v : Index q r w) (c d : ℝ) :
    row (graph F C P).Adj (stack (fun _ => c) (fun _ => d)) (R v) =
      B*(d+d) + x*(B*(c+c)) := by
  rw [stack_right]
  simp [act,moves,C.size,C.sizeV,mul_add]

variable [Fact q.Prime]

theorem constant_left (v : Index q r w) (a : Fin x) (c d : ℝ) :
    row (graph F C P).Adj (stack (fun _ => c) (fun _ => d)) (L v a) =
      x*(B*(c+c)) + B*(d+d) := by
  rw [left_row]
  simp [act,moves,L,R,stack,F.size,C.size,C.sizeV,mul_add]

theorem profile_mem : InAdjKernel (graph F C P) (profile q r w x) := by
  rintro (⟨v,a⟩|⟨v,⟨⟩⟩)
  · exact (constant_left F C P v a 1 (-x)).trans (by ring)
  · exact (constant_right F C P v 1 (-x)).trans (by ring)

theorem degree : regularDegree (graph F C P) (2*(x+1)*B) := by
  intro v
  have reg : row (graph F C P).Adj (stack (fun _ => 1) (fun _ => 1)) v =
      (2*(x+1)*B:ℝ) := by
    rcases v with ⟨u,a⟩|⟨u,⟨⟩⟩
    · exact (constant_left F C P u a 1 1).trans (by ring)
    · exact (constant_right F C P u 1 1).trans (by ring)
  have line : (stack (fun _ => 1) (fun _ => 1) : Vertex q r w x → ℝ) = fun _ => 1 := by
    funext i
    cases i <;> rfl
  rw [line,row,count.cast,mul_one] at reg
  exact_mod_cast reg

variable [Fact w.Prime] (D : Bounds q r w x B)
include D

theorem collapse (a : Fin x) (y : Vertex q r w x → ℝ) (h : InAdjKernel (graph F C P) y) :
    ∃ f g, y=stack f g := by
  let f := fun i => y (L i a)
  let g := fun i => y (R i)
  have u (v) (j) : act F.S C.U P.t (fun i => y (L i j)) v = -(act {0} C.V P.b g v) :=
    eq_neg_of_add_eq_zero_left ((left_row F C P y v j).symm.trans (h _))
  refine ⟨f,g,?_⟩
  funext v
  rcases v with ⟨i,j⟩|⟨i,⟨⟩⟩
  · exact congrFun (recover F C P D (fun v => y (L v j)) f
      (fun k => (u k j).trans (u k a).symm)) i
  · rfl

theorem nut (hs : safe r P.t P.b) : IsNut (graph F C P) := by
  have xp : 0<x := by have := D.labels; omega
  let a : Fin x := ⟨0,xp⟩
  refine ⟨⟨R 0⟩,profile q r w x,?_,fun y => ⟨fun h => ?_,?_⟩⟩
  · rintro (u|v)
    · exact one_ne_zero
    · exact neg_ne_zero.mpr (by exact_mod_cast xp.ne' : (x:ℝ)≠0)
  · obtain ⟨f,g,rfl⟩ := collapse F C P D a y h
    have l (v) : act F.S C.U P.t f v + act {0} C.V P.b g v = 0 :=
      (left_row F C P (stack f g) v a).symm.trans (h _)
    have u (v) : act {0} C.U 1 g v + x * act {0} C.V P.b f v = 0 :=
      (stack_right F C P f g v).symm.trans (h _)
    obtain ⟨p,z⟩ := flat_arrays F C P D hs f g l u
    have eg : g 0 = f 0 * -(x:ℝ) := by
      have e := u 0
      simp [act,moves,p,z,C.size,C.sizeV] at e
      apply mul_left_cancel₀ (by exact_mod_cast D.pos.ne' : (B:ℝ)≠0)
      linear_combination e / 2
    refine ⟨f 0,?_⟩
    rintro (⟨i,j⟩|⟨i,⟨⟩⟩)
    · exact (p i).trans (mul_one _).symm
    · exact (z i).trans eg
  · rintro ⟨c,h⟩ i
    change row (graph F C P).Adj y i = 0
    rw [funext h,row]
    simp only [← mul_ite_zero,← mul_sum]
    exact mul_eq_zero_of_right c (profile_mem F C P i)

end NutDensity.Lift
end
end

section
noncomputable section
open NutBlocks NutInc Nut19 Finset
namespace NutDensity.Lift
variable {q r w x B : ℕ} [NeZero q] [NeZero r] [Fact w.Prime]
variable (F : Frame q x) (C : Cosets w B) (P : Slopes r)

omit [NeZero r] [Fact w.Prime] in
theorem coordinated {p : Equiv.Perm (ZMod q)} {s : Equiv.Perm (Ix r w)}
    (hp : preserves (torus F.S) p) (hs : aligned C s) (u : Equiv.Perm (Fin x)) :
    (board F C P).Motion ((p.prodCongr s).prodCongr u,u)
      ((p.prodCongr s).prodCongr (Equiv.refl _),Equiv.refl _) :=
  ⟨fun _ => rfl,fun _ => rfl,
    fun _ _ => and_congr (and_congr (hp _ _) (hs _ (.inl rfl) _ _ _)) u.injective.eq_iff,
    fun _ _ => and_congr (and_congr p.injective.eq_iff (hs _ (.inl rfl) _ _ _)) Iff.rfl,
    fun _ _ => and_congr p.injective.eq_iff (hs _ (.inr rfl) _ _ _)⟩

omit [NeZero r] in
theorem pattern (hx : 0 < x) : (board F C P).Pattern := by
  let a : Fin x := ⟨0,hx⟩
  obtain ⟨j,hj⟩ := F.good.neighbor 0
  obtain ⟨m,hm⟩ := card_pos.mp (show 0<C.V.card by rw [C.sizeV]; exact C.positive)
  let b : Ix r w := ((P.b : ZMod r),m)
  refine ⟨⟨⟨((0,0),a),((j,0+((P.t:ZMod r),(1:ZMod w))),a),⟨hj,1,C.one,.inl rfl⟩,rfl⟩,?_⟩,
    ⟨⟨((0,0),()),((0,0+((↑(1:ℕ):ZMod r),(1:ZMod w))),()),⟨rfl,1,C.one,.inl rfl⟩,rfl⟩,?_⟩,
    fun ⟨⟨i,z⟩,_⟩ => ⟨((i,z+b),()),rfl,m,hm,.inl rfl⟩,
    fun ⟨⟨i,z⟩,_⟩ => ⟨((i,z-b),a),rfl,m,hm,.inl (sub_add_cancel ..).symm⟩,?_⟩
  · rintro ⟨⟨i,z⟩,l⟩ ⟨⟨j,w⟩,m⟩ ⟨⟨k,r'⟩,b⟩ ⟨⟨v,c⟩,d⟩ h g
    obtain ⟨p,hp,pi,pj⟩ := F.good.act h.1.1 g.1.1
    obtain ⟨s,hs,si,sj⟩ := map_step (C:=C) (T:=C.U) (.inl rfl) h.1.2 g.1.2
    have u : l=m := h.2
    have z : b=d := g.2
    subst m d
    refine ⟨_,_,coordinated F C P hp hs (Equiv.swap l b),Or.inl ⟨?_,?_⟩⟩
    · exact Prod.ext (Prod.ext pi si) (by simp)
    · exact Prod.ext (Prod.ext pj sj) (by simp)
  · rintro ⟨⟨i,z⟩,⟨⟩⟩ ⟨⟨j,w⟩,⟨⟩⟩ ⟨⟨k,r'⟩,⟨⟩⟩ ⟨⟨v,c⟩,⟨⟩⟩ h g
    obtain ⟨p,hp,pi⟩ := F.good.trans i k
    obtain ⟨s,hs,si,sj⟩ := map_step (C:=C) (T:=C.U) (.inl rfl) h.1.2 g.1.2
    have e : i=j := h.1.1
    have d : k=v := g.1.1
    subst j v
    exact ⟨_,_,(coordinated F C P hp hs (Equiv.refl _)).rev,
      Or.inl ⟨Prod.ext (Prod.ext pi si) rfl,Prod.ext (Prod.ext pi sj) rfl⟩⟩
  · rintro ⟨⟨i,z⟩,l⟩ ⟨⟨j,w⟩,⟨⟩⟩ ⟨⟨k,r'⟩,b⟩ ⟨⟨v,c⟩,⟨⟩⟩ h g
    obtain ⟨p,hp,pi⟩ := F.good.trans i k
    obtain ⟨s,hs,si,sj⟩ := map_step (C:=C) (T:=C.V) (.inr rfl) h.2 g.2
    have e : i=j := h.1
    have d : k=v := g.1
    subst j v
    exact ⟨_,_,coordinated F C P hp hs (Equiv.swap l b),
      Prod.ext (Prod.ext pi si) (by simp), Prod.ext (Prod.ext pi sj) rfl⟩

theorem realized [Fact q.Prime] (D : Bounds q r w x B) (hs : safe r P.t P.b) :
    IsNut (graph F C P) ∧ HasVertexOrbits (graph F C P) 2 ∧ HasEdgeOrbits (graph F C P) 3 ∧
      regularDegree (graph F C P) (2*(x+1)*B) := by
  have h := nut F C P D hs
  have odd : Odd (Fintype.card (Vertex q r w x)) := by
    have oq := (Fact.out : q.Prime).odd_of_ne_two (by have := D.labels; have := D.room; omega)
    have ow := (Fact.out : w.Prime).odd_of_ne_two (by have := D.small; have := D.pos; omega)
    rw [order]
    exact ((D.even.add_one.mul oq).mul ow).mul D.odd
  have g := (pattern F C P (by have := D.labels; omega)).witness odd h
  exact ⟨h,g.2.2.1,g.2.2.2,degree F C P⟩

end NutDensity.Lift
end
end

section
/-! The right-side edges run in two directions, with B choices of
each sign. Under any relabelling of this graph the projected increment
on a fixed right step cannot reverse at the next step. -/
noncomputable section
open NutInc NutBlocks Nut19 Finset Classical
namespace NutDensity.Lift

variable {r w B q : ℕ}
def rim (C : Cosets w B) (i j : Index q r w) :=
  i.1=j.1 ∧ walk C.U 1 i.2 j.2
def run (v : Index q r w) : ZMod r := v.2.1
def go (q r w : ℕ) : Index q r w := (0,1,1)

theorem along (C : Cosets w B) (i : Index q r w) : rim C i (i+go q r w) := by
  refine ⟨(add_zero _).symm,1,C.one,.inl ?_⟩
  simp [go]

theorem rim_move {C : Cosets w B} {i j : Index q r w} (a : Index q r w) :
    rim C (i+a) (j+a) ↔ rim C i j := by
  unfold rim
  simp only [Prod.fst_add,Prod.snd_add,add_left_inj]
  rw [add_comm i.2,add_comm j.2]
  exact and_congr_right (fun _ => aligned.translation C a.2 _ (.inl rfl) _ _ _)

def sign {r : ℕ} (c : ZMod r) := c=1 ∨ c= -1

theorem rim_sign {C : Cosets w B} {i j : Index q r w} (h : rim C i j) :
    run j=run i+1 ∨ run j=run i-1 := by
  simpa only [run,jump,Nat.cast_one] using project h.2

variable [NeZero q] [NeZero r] [NeZero w]
variable {C : Cosets w B}

theorem sign_count (C : Cosets w B) (lo : 5 ≤ r) (i : Index q r w) {c : ZMod r} (hc : sign c) :
    count (fun j => rim C i j ∧ run j=run i+c)=B := by
  have anti : (1:ZMod r)≠ -1 := by
    simpa using (show small r 1 from ⟨by decide,by omega⟩).anti
  let A := fun c : ZMod r => univ.filter (fun j => rim C i j ∧ run j=run i+c)
  have eq (d : ZMod r) : count (fun j => rim C i j ∧ run j=run i+d)=(A d).card := by
    unfold count A
    congr 1
    ext u
    simp
  rw [eq]
  rcases hc with rfl|rfl
  · let f (u : ZMod w) : Index q r w := (i.1,i.2+((1:ZMod r),u))
    have inject : Function.Injective f :=
      fun _ _ g => congrArg Prod.snd (add_left_cancel (congrArg Prod.snd g))
    have e : A 1=C.U.image f := by
      ext j
      simp only [A,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · rintro ⟨⟨a,u,m,z|z⟩,v⟩
        · exact ⟨u,m,Prod.ext a (by simp [f,z])⟩
        · change j.2.1=i.2.1+1 at v
          rw [z,Prod.fst_sub,Nat.cast_one,sub_eq_add_neg] at v
          exact (anti (add_left_cancel v).symm).elim
      · rintro ⟨u,m,rfl⟩
        exact ⟨⟨rfl,u,m,.inl (by simp [f])⟩,rfl⟩
    rw [e,card_image_of_injective _ inject,C.size]
  let f (u : ZMod w) : Index q r w := (i.1,i.2-((1:ZMod r),u))
  have inject : Function.Injective f :=
    fun _ _ g => congrArg Prod.snd (sub_right_inj.mp (congrArg Prod.snd g))
  have e : A (-1)=C.U.image f := by
    ext j
    simp only [A,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨⟨a,u,m,z|z⟩,v⟩
      · change j.2.1=i.2.1+ -1 at v
        rw [z,Prod.fst_add,Nat.cast_one] at v
        exact (anti (add_left_cancel v)).elim
      · exact ⟨u,m,Prod.ext a (by simp [f,z])⟩
    · rintro ⟨u,m,rfl⟩
      exact ⟨⟨rfl,u,m,.inr (by simp [f])⟩,by simp [run,f,sub_eq_add_neg]⟩
  rw [e,card_image_of_injective _ inject,C.size]

end NutDensity.Lift
end
end

section
noncomputable section
open NutInc NutBlocks Finset Classical
namespace NutDensity.Lift
variable {r w q B : ℕ} {C : Cosets w B}

private theorem no_turn (lo : 5≤r) {x y c : ZMod r} (hc : sign c)
    (a : y=x+1 ∨ y=x-1) (b : x+c+c=y+1 ∨ x+c+c=y-1) : y=x+c := by
  have n (u : ℕ) (l : 0<u) (h : u<r) : (u:ZMod r) ≠ 0 :=
    fun eq => (Nat.not_dvd_of_pos_of_lt l h) ((ZMod.natCast_eq_zero_iff ..).mp eq)
  have two : (2:ZMod r)≠0 := by exact_mod_cast n 2 (by decide) (by omega)
  have four : (4:ZMod r)≠0 := by exact_mod_cast n 4 (by decide) (by omega)
  rcases hc with rfl|rfl
  · rcases a with a|a
    · exact a
    exfalso
    rcases b with b|b
    · apply two; linear_combination b+a
    · apply four; linear_combination b+a
  rcases a with a|a
  · exfalso
    rcases b with b|b
    · apply four; linear_combination -b-a
    · apply two; linear_combination -b-a
  rwa [← sub_eq_add_neg]

variable [NeZero r] [NeZero w] [NeZero q]
variable (f : Equiv.Perm (Index q r w)) (h : preserves (rim C) f) (lo : 5 ≤ r)
include h lo

theorem continue_step (x : Index q r w) {c : ZMod r} (hc : sign c)
    (e : run (f (x+go q r w))=run (f x)+c) :
    run (f (x+go q r w+go q r w)) = run (f (x+go q r w))+c := by
  let u := go q r w
  let P := fun a y => rim C a y ∧ run (f y)=run (f a)+c
  have size (a) : count (P a)=B := by
    apply Eq.trans _ (sign_count C lo (f a) hc)
    exact count.relabel f (fun y => and_congr (h ..) Iff.rfl)
  let R (y) := P (x+u) (y+u)
  have sz : count R=B := by
    apply Eq.trans _ (size (x+u))
    exact count.relabel (Equiv.addRight u) (fun y => Iff.rfl)
  have sub (y) (g : R y) : P x y := by
    have n : rim C x y := (rim_move u).mp g.1
    refine ⟨n,no_turn lo hc (rim_sign ((h ..).mpr n)) ?_⟩
    have m := rim_sign ((h ..).mpr (along C y))
    rw [← e,← g.2]
    exact m
  let bag := fun p : Index q r w → Prop => univ.filter p
  have seen (p) (y) : y∈bag p ↔ p y := by simp [bag]
  let A := bag R
  let E := bag (P x)
  have eq : A=E := eq_of_subset_of_card_le
    (fun y m => (seen (P x) y).mpr (sub y ((seen R y).mp m)))
    ((size x).trans sz.symm).le
  have m : x+u∈E := (seen _ _).mpr ⟨along C x,e⟩
  rw [← eq] at m
  exact ((seen R _).mp m).2

theorem linear_run (co : Nat.Coprime w r) :
    ∃ a c : ZMod r, sign c ∧ ∀ z : ZMod r, ∀ v : ZMod w, run (f (0,z,v))=a+z*c := by
  let u := go q r w
  let a := run (f 0)
  have adj := rim_sign ((h ..).mpr (along C 0))
  obtain ⟨c,hc,e⟩ : ∃ c, sign c ∧ run (f (0+u))=a+c := by
    rcases adj with e|e
    · exact ⟨1,.inl rfl,e⟩
    · exact ⟨-1,.inr rfl,e.trans (sub_eq_add_neg _ _)⟩
  have walk (m : ℕ) : run (f (m • u))=a+(m:ZMod r)*c ∧
      run (f (m • u + u))=run (f (m • u))+c := by
    induction m with
    | zero => simp only [zero_smul,Nat.cast_zero,zero_mul,add_zero]; exact ⟨rfl,e⟩
    | succ n ih =>
      rw [succ_nsmul,Nat.cast_succ]
      exact ⟨by rw [ih.2,ih.1]; ring,continue_step f h lo (n • u) hc ih.2⟩
  refine ⟨a,c,hc,fun z v => ?_⟩
  obtain ⟨m,r₁,r₂⟩ := Nat.chineseRemainder co.symm z.val v.val
  have ez : (m : ZMod r)=z := ((ZMod.natCast_eq_natCast_iff ..).mpr r₁).trans (ZMod.natCast_zmod_val _)
  have ev : (m : ZMod w)=v := ((ZMod.natCast_eq_natCast_iff ..).mpr r₂).trans (ZMod.natCast_zmod_val _)
  have g : m • u=(0,z,v) := by
    simp only [u,go,Prod.smul_mk,smul_zero,nsmul_eq_mul,mul_one,ez,ev]
  rw [←g,(walk m).1,ez]

end NutDensity.Lift
end
end

section
noncomputable section
open NutInc Nut19 NutBlocks Classical
namespace NutDensity.Lift
variable {q r w x B : ℕ} [NeZero q] [NeZero r] [NeZero w]
variable {F : Frame q x} {C : Cosets w B} {P Q : Slopes r}

abbrev Iso (F : Frame q x) (C : Cosets w B) (P Q : Slopes r) :=
  graph F C P ≃g graph F C Q

variable [Fact q.Prime]
theorem profile_iso (big : 2 ≤ x) (h : IsNut (graph F C P)) (e : Iso F C P Q) :
    ∀ v, profile q r w x (e v) = profile q r w x v := by
  obtain ⟨_,w₀,_,span⟩ := h
  let u := profile q r w x
  have m : InAdjKernel (graph F C P) (fun v => u (e v)) := by
    intro i
    refine Eq.trans ?_ (profile_mem F C Q (e i))
    exact Fintype.sum_equiv e.toEquiv _ _ fun j => by
      change (if (graph F C P).Adj i j then u (e j) else 0) =
        if (graph F C Q).Adj (e i) (e j) then u (e j) else 0
      simp only [e.map_rel_iff]
  obtain ⟨a,h₁⟩ := (span _).mp (profile_mem F C P)
  obtain ⟨d,h₂⟩ := (span _).mp m
  let i : Fin x := ⟨0,by omega⟩
  have le : (2:ℝ) ≤ x := by exact_mod_cast big
  have nz : a ≠ 0 := by
    have g : 1 = a*w₀ (L 0 i) := h₁ (L 0 i)
    intro z
    rw [z,zero_mul] at g
    exact one_ne_zero g
  have l (v) : u (e v) = d/a * u v := by
    change u (e v) = d/a * profile q r w x v
    rw [h₁,h₂,← mul_assoc,div_mul_cancel₀ _ nz]
  have fix : d/a = 1 := by
    have c : u (e (L 0 i)) = d/a*1 := l _
    have g : u (e (R 0)) = d/a* -(x:ℝ) := l _
    rw [mul_one] at c
    generalize e (L 0 i) = v at c
    generalize e (R 0) = y at g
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

theorem right_image (big : 2 ≤ x) (h : IsNut (graph F C P)) (e : Iso F C P Q) (z : Index q r w) :
    ∃ j, e (R z) = R j := by
  have g := profile_iso big h e (R z)
  generalize e (R z) = w₀ at g ⊢
  rcases w₀ with a|⟨j,⟨⟩⟩
  · change (1:ℝ) = -(x:ℝ) at g
    linarith [Nat.cast_nonneg (α:=ℝ) x]
  exact ⟨j,rfl⟩

theorem left_image (big : 2 ≤ x) (h : IsNut (graph F C P)) (e : Iso F C P Q)
    (z : Index q r w) (a : Fin x) : ∃ j b, e (L z a) = L j b := by
  have g := profile_iso big h e (L z a)
  generalize e (L z a) = w₀ at g ⊢
  rcases w₀ with ⟨j,b⟩|w₀
  · exact ⟨j,b,rfl⟩
  change -(x:ℝ) = 1 at g
  linarith [Nat.cast_nonneg (α:=ℝ) x]

theorem restrict_right (big : 2 ≤ x) (h : IsNut (graph F C P)) (e : Iso F C P Q) :
    ∃ f : Equiv.Perm (Index q r w), preserves (rim C) f ∧ ∀ v, e (R v) = R (f v) := by
  choose u a using right_image big h e
  have inj : Function.Injective u := by
    intro v z g
    have d : e (R v)=e (R z) := by rw [a,a,g]
    exact congrArg Prod.fst (Sum.inr.inj (e.injective d))
  let f := Equiv.ofBijective u ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨f,fun v z => ?_,a⟩
  have rel (P : Slopes r) (t y : Index q r w) :
      (graph F C P).Adj (R t) (R y) ↔ rim C t y := ⟨And.left,fun b => ⟨b,rfl⟩⟩
  change rim C (u v) (u z) ↔ rim C v z
  rw [← rel Q,← rel P,← a,← a,e.map_rel_iff]

end NutDensity.Lift
end
end

section
noncomputable section
open NutInc Nut19 NutBlocks Finset Classical
namespace NutDensity.Lift
variable {r w q x B t u : ℕ} [NeZero r]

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

theorem identify (o : Odd r) (ht : small r t) (hu : small r u)
    {a c z v : ZMod r} (hc : sign c)
    (p : jump u v (a+(z+t)*c)) (m : jump u v (a+(z-t)*c)) :
    v=a+z*c ∧ t=u := by
  rcases hc with rfl|rfl
  · rw [mul_one,←add_assoc] at p
    rw [mul_one,←add_sub_assoc] at m
    rw [mul_one]
    exact midpoint o ht hu p m
  rw [show a+(z+t)*(-1) = a+z*(-1)-t by ring] at p
  rw [show a+(z-t)*(-1) = a+z*(-1)+t by ring] at m
  exact midpoint o ht hu m p

variable [NeZero q] [NeZero w] [Fact q.Prime]
variable {F : Frame q x} {C : Cosets w B} {P Q : Slopes r}

omit [NeZero w] in
theorem read_cross (h : Iso F C P Q)
    {a c : ZMod r} (lin : ∀ z v, ∃ j : Index q r w,
      h (R (0,z,v))=R j ∧ run j=a+z*c)
    (o : Odd r) (hc : sign c)
    {z : ZMod r} {v : ZMod w} {l l' : Fin x} {i : Index q r w}
    (e : h (L (0,z,v) l)=L i l') : run i=a+z*c ∧ P.b=Q.b := by
  obtain ⟨m,hm⟩ := card_pos.mp (show 0<C.V.card by rw [C.sizeV]; exact C.positive)
  obtain ⟨p,hp,sp⟩ := lin (z+P.b) (v+m)
  obtain ⟨n,hn,sn⟩ := lin (z-P.b) (v-m)
  have d := h.map_rel_iff.mpr (show (graph F C P).Adj (L (0,z,v) l)
    (R (0,z+P.b,v+m)) from ⟨rfl,m,hm,.inl rfl⟩)
  have t := h.map_rel_iff.mpr (show (graph F C P).Adj (L (0,z,v) l)
    (R (0,z-P.b,v-m)) from ⟨rfl,m,hm,.inr rfl⟩)
  rw [e,hp] at d
  rw [e,hn] at t
  apply identify o P.hb Q.hb hc
  · rw [←sp]; exact project d.2
  rw [←sn]; exact project t.2

theorem rigid (D : Bounds q r w x B) (lo : 5≤r)
    (nut : IsNut (graph F C P)) (e : Iso F C P Q) : P=Q := by
  obtain ⟨f,h,ef⟩ := restrict_right D.labels nut e
  obtain ⟨a,c,hc,lin⟩ := linear_run f h lo D.cop
  have step (z v) : ∃ j : Index q r w, e (R (0,z,v))=R j ∧ run j=a+z*c :=
    ⟨_,ef _,lin z v⟩
  let l : Fin x := ⟨0,by have := D.labels; omega⟩
  obtain ⟨p,j,u⟩ := left_image D.labels nut e (0,0+P.t,0+1) l
  obtain ⟨m,k,v⟩ := left_image D.labels nut e (0,0-P.t,0-1) l
  have bp := read_cross e step D.odd hc u
  have bm := read_cross e step D.odd hc v
  obtain ⟨y,b,ey⟩ := left_image D.labels nut e (1,0,0) l
  have edge : torus F.S 1 0 := by
    unfold torus; rw [zero_sub]; exact F.neg _ F.one
  have pe := e.map_rel_iff.mpr (show (graph F C P).Adj (L (1,0,0) l) (L (0,0+P.t,0+1) l)
    from ⟨⟨edge,1,C.one,.inl rfl⟩,rfl⟩)
  have me := e.map_rel_iff.mpr (show (graph F C P).Adj (L (1,0,0) l) (L (0,0-P.t,0-1) l)
    from ⟨⟨edge,1,C.one,.inr rfl⟩,rfl⟩)
  rw [ey,u] at pe
  rw [ey,v] at me
  apply Slopes.ext _ bp.2
  refine (identify (v:=run y) (a:=a) (z:=0) D.odd P.ht Q.ht hc ?_ ?_).2
  · rw [← bp.1]; exact project pe.1.2
  rw [← bm.1]; exact project me.1.2

end NutDensity.Lift
end
end
