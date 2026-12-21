import NutOrderPhysical

section
noncomputable section
open Function Nut19 NutBlocks NutDensity Finset Classical
namespace NutPrime
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p d : ℕ}

/-- An affine coordinate with an order-p translation give a level system. -/
theorem affine_deck (n : Fintype.card W=17*p)
    (nut : IsNut G) (C : Colours G) (ed : HasEdgeOrbits G 3)
    (pr : p.Prime) (large : 16^16<p) (f : W → ZMod p)
    (P : Equiv.Perm W) (aut : ∀ x y, G.Adj (P x) (P y) ↔ G.Adj x y)
    (hp : P^p=1) (raise : ∀ x, f (P x)=f x+1)
    (h : ∀ g : G ≃g G, ∃ u b : ZMod p, u≠0 ∧ ∀ x, f (g x)=u*f x+b) :
    ∃ R : Deck G p, R.C=C ∧ R.f=f ∧ ∀ z x, (R.T z).val x=step P z x := by
  let : Fact p.Prime := ⟨pr⟩
  have ne (x) : P x ≠ x := by
    intro e
    have a := raise x
    rw [e] at a
    exact one_ne_zero (add_left_cancel (a.symm.trans (add_zero _).symm))
  have law (a : ZMod p) (x : W) : f (step P a x)=f x+a := by
    have seq (k : ℕ) : f (P^[k] x)=f x+k := by
      induction k with
      | zero => simp
      | succ k ih => rw [iterate_succ_apply',raise,ih,Nat.cast_succ,add_assoc]
    simpa only [ZMod.natCast_zmod_val,step] using seq a.val
  let I := {x : W // f x=0}
  let e : I × ZMod p ≃ W :=
    { toFun := fun u => step P u.2 u.1.val
      invFun := fun x => (⟨step P (-f x) x,by rw [law,add_neg_cancel]⟩,f x)
      left_inv := by
        rintro ⟨i,z⟩
        apply Prod.ext
        · apply Subtype.ext
          change step P (-f (step P z i.val)) (step P z i.val)=i.val
          rw [law,i.property,zero_add,step_sum hp ne,neg_add_cancel]
          simp [step]
        exact (law z i.val).trans (by rw [i.property,zero_add])
      right_inv := by
        intro x
        change step P (f x) (step P (-f x) x)=x
        rw [step_sum hp ne,add_neg_cancel]
        simp [step] }
  let T : Rails G I p :=
    { e := e, adj := by
        intro i j z w a
        change G.Adj (step P (z+a) i.val) (step P (w+a) j.val) ↔ _
        rw [add_comm z,add_comm w,←step_sum hp ne,←step_sum hp ne,step_adj (G:=G) aut]
        rfl }
  have l : T.linearAlong f 1 := by
    intro x a
    obtain ⟨⟨i,z⟩,rfl⟩ := T.e.surjective x
    rw [T.go,mul_one]
    change f (step P (z+a) i.val) = f (step P z i.val)+a
    rw [law,law,add_assoc]
  have o : Odd (Fintype.card W) := by rw [n]; exact Odd.mul (by decide) (pr.odd_of_ne_two (by omega))
  obtain ⟨m,b⟩ := get_levels l h C
  let R : Deck G p :=
    { C := C, f := f, m := m, size := b.total n, law := b, nut := nut,
      three := three C o nut ed,
      T := fun z => ⟨P^z.val,fun _ _ => by
        rw [Equiv.Perm.coe_pow]
        exact step_adj (G:=G) aut z _ _⟩,
      zero := Subtype.ext (by simp),
      add := fun i j => Subtype.ext (Equiv.ext fun v => by
        change (P^(i+j).val) v=(P^i.val) ((P^j.val) v)
        rw [Equiv.Perm.coe_pow,Equiv.Perm.coe_pow,Equiv.Perm.coe_pow]
        exact (step_sum hp ne i j v).symm),
      raise := fun i x => by
        change f ((P^i.val) x)=_
        rw [Equiv.Perm.coe_pow]
        exact law i x,
      large := large, prime := pr }
  exact ⟨R,rfl,rfl,fun z x => by
    change (P^z.val) x=_
    rw [Equiv.Perm.coe_pow]
    rfl⟩

section
variable (n : Fintype.card W=17*p)
    (nut : IsNut G) (vo : HasVertexOrbits G 2) (ed : HasEdgeOrbits G 3)
    (pr : p.Prime) (large : 16^16<p) (f : W → ZMod p)
    (P : Equiv.Perm W) (aut : ∀ x y, G.Adj (P x) (P y) ↔ G.Adj x y)
    (hp : P^p=1) (raise : ∀ x, f (P x)=f x+1)
    (h : ∀ g : G ≃g G, ∃ u b : ZMod p, u≠0 ∧ ∀ x, f (g x)=u*f x+b)

include n nut vo ed pr large aut hp raise h

theorem affine_prices (width : within G d) : fit p d := by
  have o : Odd (Fintype.card W) := by rw [n];exact Odd.mul (by decide) (pr.odd_of_ne_two (by omega))
  obtain ⟨c,onto,e⟩ := vo
  obtain ⟨R,_⟩ := affine_deck n nut ⟨c,onto,e⟩ ed pr large f P aut hp raise h
  by_cases a : d≤25
  · exact R.small_bound o width a
  by_cases j : sparse p
  · have b := from_deck R j o width ed
    exact .inr (.inr (.inr ⟨b.2.2,b.1⟩))
  unfold fit
  by_contra no
  exact j ⟨pr,by omega,by omega,by omega,by omega⟩

theorem affine_sizes (bad : ¬4∣p-1 ∧ ¬3∣p-1 ∧ ¬5∣p-1 ∧ ¬7∣p-1)
    (width : within G d) :
    13 ∣ p-1 ∧ 26≤d ∧ ∃ x y, (¬∃ g : G ≃g G, g x=y) ∧
       count (fun z => ∃ g : G ≃g G, g x=z)=13*p ∧
       count (fun z => ∃ g : G ≃g G, g y=z)=4*p := by
  have o : Odd (Fintype.card W) := by rw [n];exact Odd.mul (by decide) (pr.odd_of_ne_two (by omega))
  obtain ⟨c,onto,e⟩ := vo
  obtain ⟨R,_⟩ := affine_deck n nut ⟨c,onto,e⟩ ed pr large f P aut hp raise h
  obtain ⟨v,j,k⟩ := from_deck R ⟨pr,bad⟩ o width ed
  have at_col (i : Fin 2) {x} (t : R.C.c x=i) :
      count (fun z => ∃ g : G ≃g G, g x=z)=Fintype.card (R.C.Part i) := by
    rw [show (fun z => ∃ g : G ≃g G, g x=z)=(fun z => R.C.c z=i) from
      funext fun z => propext ((R.C.orbit x z).symm.trans (by rw [t];exact eq_comm))]
    rw [Fintype.card_subtype,← Levels.count_filter]
  obtain ⟨x,hx⟩ := R.C.onto 0
  obtain ⟨y,hy⟩ := R.C.onto 1
  have size := R.C.card 0 1 (by decide)
  refine ⟨v,k,?_⟩
  rcases j with m|m
  · exact ⟨x,y,fun b => (by have := (R.C.orbit x y).mpr b;omega),
      (at_col _ hx).trans m,(at_col _ hy).trans (by omega)⟩
  exact ⟨y,x,fun b => (by have := (R.C.orbit y x).mpr b;omega),
    (at_col _ hy).trans m,(at_col _ hx).trans (by omega)⟩

end
end NutPrime
end
end

section
/-! A fixed-point-free automorphism, on the vertices of a given graph. -/
noncomputable section
open Function Nut19 NutBlocks NutDensity NutInc Finset Classical
namespace NutPrime
variable {W : Type} {G : SimpleGraph W} {p s d : ℕ}

variable [Fintype W]

theorem chart (prime : p.Prime) (size : Fintype.card W=s*p) (pos : 0<s)
    (large : 2*(2*d+1)^s<p) (dp : 0<d) (connect : Irred G) (cap : within G d)
    (P : G ≃g G) (hp : P.toEquiv^p=1) (free : ∀ x, P x≠x) :
    ∃ f : W → ZMod p, (∀ x, f (P x)=f x+1) ∧
    ∀ g : G ≃g G, ∃ u b : ZMod p, u≠0 ∧ ∀ x, f (g x)=u*f x+b := by
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨I,fin,T,t⟩ := coordinate_action (G:=G) (fun _ _ => P.map_rel_iff) hp free
  have c := Nat.eq_of_mul_eq_mul_right prime.pos (T.card.trans size)
  subst s
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
  obtain ⟨f,l,h⟩ := polynomial_chart T i connect cap dp large
  refine ⟨f,fun x => ?_,h⟩
  have w := l x 1
  rw [t,step,ZMod.val_one,iterate_one,mul_one] at w
  exact w

end NutPrime
end
end

section
/-! Recover the actual cycles of a prescribed translation, including
motions realizing any specified ordered pair of adjacent vertices. -/
noncomputable section
open Nut19 NutBlocks NutDensity Finset Classical
open scoped Sym2
namespace NutPrime
variable {W I : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ}

def matching (G : SimpleGraph W) (P : Equiv.Perm W) (p : ℕ) : Prop :=
  ∀ (g : G ≃g G) (x y : W), G.Adj x y →
    ∃ (h : G ≃g G) (u : ZMod p), u≠0 ∧ h x=g x ∧ h y=g y ∧
      ∀ (b : ZMod p) (z : W), h (step P b z)=step P (u*b) (h z)

theorem match_normalizer (n : Fintype.card W=17*p)
    (nut : IsNut G) (vo : HasVertexOrbits G 2) (ed : HasEdgeOrbits G 3)
    (pr : p.Prime) (large : 16^16<p) (f : W → ZMod p)
    (P : Equiv.Perm W) (aut : ∀ x y, G.Adj (P x) (P y) ↔ G.Adj x y)
    (hp : P^p=1) (raise : ∀ x, f (P x)=f x+1)
    (h : ∀ g : G ≃g G, ∃ u b : ZMod p, u≠0 ∧ ∀ x, f (g x)=u*f x+b)
    (condition : sparse p ∨ ∀ (g : G ≃g G) (u b : ZMod p),
      (∀ x, f (g x)=u*f x+b) → u=1 ∨ u= -1) : matching G P p := by
  obtain ⟨c,r,q⟩ := vo
  obtain ⟨R,_,e,t⟩ := affine_deck n nut ⟨c,r,q⟩ ed pr large f P aut hp raise h
  let : R.Slim := ⟨condition.imp_right (by
    intro a g u s
    obtain ⟨x⟩ := nut.1
    refine a (iso g) u (f (g.val x)-u*f x) (fun y => ?_)
    have w := s x y
    rw [e] at w
    change f (g.val y)=_
    linear_combination w)⟩
  intro g x y edge
  obtain ⟨u,v,s⟩ := R.slopes (elem g)
  obtain ⟨j,d,l,k⟩ := R.combine_local edge s
  refine ⟨iso j,u,v,l,k,fun b z => ?_⟩
  have a := d b z
  rw [t,t] at a
  exact a

namespace Rails

variable (T : Rails G I p)

def ix (x : W) := (T.e.symm x).1

omit [Fintype W] in
theorem ix_at (i : I) (z : ZMod p) : T.ix (T.e (i,z))=i := by simp [ix]

omit [Fintype W] in
theorem cell_size [NeZero p] (i : I) : Nat.card {x : W // T.ix x=i}=p := by
  let e (z : ZMod p) : {x : W // T.ix x=i} := ⟨T.e (i,z),T.ix_at i z⟩
  have h : Function.Bijective e := by
    refine ⟨fun z w k => congrArg Prod.snd (T.e.injective (congrArg Subtype.val k)),?_⟩
    rintro ⟨x,h⟩
    obtain ⟨⟨b,z⟩,rfl⟩ := T.e.surjective x
    rw [T.ix_at] at h
    subst b
    exact ⟨z,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective e h),Nat.card_eq_fintype_card,ZMod.card]

omit [Fintype W] in
theorem same_iff {x y} : T.ix x=T.ix y ↔ ∃ z, T.shift z x=y := by
  obtain ⟨⟨i,a⟩,rfl⟩ := T.e.surjective x
  obtain ⟨⟨j,b⟩,rfl⟩ := T.e.surjective y
  rw [T.ix_at,T.ix_at]
  constructor
  · rintro rfl
    exact ⟨b-a,by rw [T.go,add_sub_cancel]⟩
  rintro ⟨z,h⟩
  rw [T.go] at h
  exact congrArg Prod.fst (T.e.injective h)

omit [Fintype W] in
theorem compatible [Fintype I] (h : G ≃g G) (u : ZMod p)
    (a : ∀ b z, h (T.shift b z)=T.shift (u*b) (h z)) : preservesCells T.ix h := by
  let k (i : I) := T.ix (h (T.e (i,0)))
  have at_ix (x) : T.ix (h x)=k (T.ix x) := by
    obtain ⟨b,t⟩ := T.same_iff.mp (T.ix_at (T.ix x) 0).symm
    exact T.same_iff.mpr ⟨u*b,(a _ _).symm.trans (congrArg h t)⟩
  have sur : Function.Surjective k := by
    intro i
    obtain ⟨x,e⟩ := h.surjective (T.e (i,0))
    exact ⟨T.ix x,(at_ix x).symm.trans ((congrArg T.ix e).trans (T.ix_at i 0))⟩
  exact ⟨Equiv.ofBijective k (Finite.surjective_iff_bijective.mp sur),at_ix⟩

end Rails

theorem recover_cells (n : Fintype.card W=17*p) (o : Odd (Fintype.card W))
    (nut : IsNut G) (vo : HasVertexOrbits G 2)
    (pr : p.Prime) (P : Equiv.Perm W) (aut : ∀ x y, G.Adj (P x) (P y) ↔ G.Adj x y)
    (hp : P^p=1) (free : ∀ x, P x≠x) (m : matching G P p) : onGraph G p := by
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨I,fin,T,t⟩ := coordinate_action (G:=G) aut hp free
  obtain ⟨c,r,q⟩ := vo
  let C : Colours G := ⟨c,r,q⟩
  refine ⟨I,fin,T.ix,Nat.eq_of_mul_eq_mul_right pr.pos (T.card.trans n),T.cell_size,?_,fun g => ?_⟩
  · intro x y a
    obtain ⟨z,v⟩ := T.same_iff.mp a
    exact ⟨_,v⟩
  have both (x y) (e : G.Adj x y) :
      ∃ h : G ≃g G, preservesCells T.ix h ∧ h x=g x ∧ h y=g y := by
    obtain ⟨h,u,_,a,b,s⟩ := m g x y e
    exact ⟨h,T.compatible h u (by intro w z;rw [t,t];exact s w z),a,b⟩
  constructor
  · intro x
    obtain ⟨y,e⟩ := Colours.neighbour x (neighbours C o nut x 0)
    obtain ⟨h,a,b,_⟩ := both x y.val e
    exact ⟨h,a,b⟩
  intro x y e
  obtain ⟨h,a,b,d⟩ := both x y e
  exact ⟨h,a,by rw [b,d]⟩

end NutPrime
end
end

section
open Nut19 NutPrime NutDensity Classical
namespace NutBlocks.Directed
variable {p : ℕ}

theorem root_sum (pr : p.Prime) (S : Finset (ZMod p)) (pos : S.Nonempty)
    (no : 0 ∉ S) (z : ℂ) (hz : z^p=1) : ∑ x∈S, z^x.val ≠ 0 := by
  let : Fact p.Prime := ⟨pr⟩
  have h : IsPrimitiveRoot (phase (1 : ZMod p) 1) p := by
    refine (IsPrimitiveRoot.iff_def ..).mpr ⟨phase_order ..,?_⟩
    intro l eq
    rw [phase,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,one_mul,mul_one,
      ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N:=p))] at eq
    apply ZMod.injective_stdAddChar at eq
    exact (ZMod.natCast_eq_zero_iff l p).mp eq
  obtain ⟨k,_,rfl⟩ := h.eq_pow_of_pow_eq_one hz
  have same (x : ZMod p) : (phase (1 : ZMod p) 1 ^ k) ^ x.val = phase (k : ZMod p) x := by
    simp only [phase,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  simp_rw [same]
  exact symbol_ne pos no id k

end NutBlocks.Directed
end
