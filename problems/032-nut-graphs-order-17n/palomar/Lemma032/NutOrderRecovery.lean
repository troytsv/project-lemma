module

public import Lemma032.NutOrderCells
public import Lemma032.NutOrderFibreActions

@[expose] public section

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

theorem translate_test {x y z} {g k : GroupOf G} (m : g∈D.N y) (s : k∈D.K)
    (eq : D.Q x z=D.Q x y) :
    G.Adj z (g.val (k.val x)) ↔ G.Adj z (k.val x) := by
  have a : k⁻¹*g*k ∈ D.N y := by simpa using D.normal m (D.K.inv_mem s)
  have b : D.Q x z ((k⁻¹*g*k).val x) := by rw [eq]; exact ⟨_,a,rfl⟩
  have w := D.q_pass b k
  rw [← D.q_fix (D.hold z _ s)] at w
  change D.Q (k.val x) z (k.val (k.val.symm (g.val (k.val x)))) at w
  rw [k.val.apply_symm_apply] at w
  exact D.q_adj w

theorem at_block {x t z} (c : D.C.c x=D.C.c z) (l : D.B x t) (h : G.Adj z t) :
    ∃ u, D.inner x u ∧ D.Q x z=D.Q x u := by
  obtain ⟨g,m,rfl⟩ := l
  refine ⟨g.val.symm z,⟨c.trans (D.colour g⁻¹ z).symm,?_⟩,D.q_fix (D.hold z g⁻¹ (D.K.inv_mem m))⟩
  apply (g.property _ _).mp
  rw [g.val.apply_symm_apply]
  exact h.symm

theorem unequal {x y w} (a : D.inner x y) (b : D.inner x w)
    (ne : D.N x≠D.N y) : D.N x≠D.N w := by
  obtain ⟨g,t⟩ := D.at_x a b
  intro eq
  have h : D.N (g.val x)=D.N (g.val y) := by
    rcases t with ⟨t,v⟩|⟨t,v⟩
    · rwa [t,v]
    rw [t,v,eq]
  have k := D.map_eq g⁻¹ h
  exact ne (by simpa using k)

def cancels (x : W) (g k : GroupOf G) :=
  ∀ z, (G.Adj z (g.val x) ↔ G.Adj z x) ∧
    (G.Adj z (g.val (k.val x)) ↔ G.Adj z (k.val x)) ∨
    (G.Adj z (k.val x) ↔ G.Adj z x) ∧ (G.Adj z (g.val (k.val x)) ↔ G.Adj z (g.val x))

theorem four_points [D.Slim] {x y} (a : D.inner x y) (ne : D.N x≠D.N y) :
    ∃ g k, g∈D.K ∧ k∈D.K ∧ g.val x≠x ∧ k.val x≠x ∧ cancels x g k := by
  obtain ⟨g,m,gx⟩ := D.acts a.1 ne
  have many : 1<Fintype.card (D.Block x) :=
    Fintype.one_lt_card_iff.mpr ⟨⟨x,D.self _⟩,⟨g.val x,D.hold x g m.1⟩,fun t =>
      gx (congrArg Subtype.val t.symm)⟩
  obtain ⟨w,b,pair⟩ := D.two_targets many a
  obtain ⟨k,n,kx⟩ := D.acts b.1 (D.unequal a b ne)
  have l := D.hold x g m.1
  have o := D.hold x k n.1
  have r := D.hold x (g*k) (D.K.mul_mem m.1 n.1)
  refine ⟨g,k,m.1,n.1,gx,kx,fun z => ?_⟩
  by_cases c : D.C.c x=D.C.c z
  swap
  · exact .inl ⟨D.cross (Ne.symm c) (D.self _) l,
      (D.cross (Ne.symm c) (D.self _) r).trans (D.cross (Ne.symm c) (D.self _) o).symm⟩
  by_cases t : ∃ v, D.B x v ∧ G.Adj z v
  swap
  · push Not at t
    exact .inl ⟨iff_of_false (t _ l) (t _ (D.self _)),iff_of_false (t _ r) (t _ o)⟩
  obtain ⟨v,h,d⟩ := t
  obtain ⟨u,i,e⟩ := D.at_block c h d
  rcases pair u i with eq|eq
  · have q := e.trans eq
    exact .inl ⟨D.translate_test m D.K.one_mem q,D.translate_test m n.1 q⟩
  have q := e.trans eq
  have h := D.translate_test (D.normal n m.1) m.1 q
  change (G.Adj z (g.val (k.val (g.val.symm (g.val x)))) ↔ _) at h
  rw [g.val.symm_apply_apply] at h
  exact .inr ⟨D.translate_test n D.K.one_mem q,h⟩

end NutPrime.Deck
end
end

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

/-- A nonconstant checkerboard annihilated by the adjacency operator is
incompatible with a nut. The fourth point is allowed to equal the first. -/
theorem linked [D.Slim] {x y} (a : D.inner x y) : D.N x=D.N y := by
  by_contra ne
  obtain ⟨g,k,_,_,ng,nk,h⟩ := D.four_points a ne
  let i := g.val x
  let j := k.val x
  let l := g.val j
  let E := fun (b v : W) => if v=b then (1:ℝ) else 0
  let u := fun v => E x v-E i v-E j v+E l v
  have s (z b) : (∑ v, if G.Adj z v then E b v else 0) =
      if G.Adj z b then 1 else 0 := by
    rw [sum_eq_single b]
    · simp [E]
    · intro c _ e; simp [E,e]
    · simp
  have ker : InAdjKernel G u := by
    intro z
    have term (v) : (if G.Adj z v then u v else 0) =
        (if G.Adj z v then E x v else 0)-(if G.Adj z v then E i v else 0)-
        (if G.Adj z v then E j v else 0)+(if G.Adj z v then E l v else 0) := by
      split <;> simp [u]
    simp only [term,sum_add_distrib,sum_sub_distrib,s]
    unfold l i j
    rcases h z with ⟨t,d⟩|⟨t,d⟩ <;> rw [t,d] <;> ring
  obtain ⟨_,v,nz,b⟩ := D.nut
  obtain ⟨r,e⟩ := (b u).mp ker
  obtain ⟨z,w⟩ := D.C.onto (1-D.C.c x)
  have nx : D.C.c z≠D.C.c x := by
    rw [w]
    generalize D.C.c x=t
    fin_cases t <;> decide
  have zero {a : W} (t : D.C.c a=D.C.c x) : E a z = 0 :=
    ite_eq_right (fun d => nx ((congrArg D.C.c d).trans t))
  have t : r=0 := by
    apply (mul_eq_zero.mp (show r*v z=0 from by
      rw [←e]
      simp only [u,zero rfl,zero (a:=i) (D.colour g x),zero (a:=j) (D.colour k x),
        zero (a:=l) ((D.colour g j).trans (D.colour k x)),sub_zero,add_zero])).resolve_right (nz z)
  have xx := e x
  have nxg : x≠i := Ne.symm ng
  have nxk : x≠j := Ne.symm nk
  simp only [u,E,ite_true,nxg,nxk,ite_false,sub_zero,t,zero_mul] at xx
  split at xx <;> norm_num at xx

end NutPrime.Deck
end
end

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

theorem shift_shift (i j : ZMod p) (x : W) :
    (D.T i).val ((D.T j).val x)=(D.T (i+j)).val x := by rw [D.add];rfl

theorem taut (x : W) : (D.T 0).val x=x := by rw [D.zero];rfl

def lift (g : GroupOf G) (u i : ZMod p) := D.T (-(u*i))*g*D.T i

theorem lift_at (g u i x) :
    (D.lift g u i).val x=(D.T (-(u*i))).val (g.val ((D.T i).val x)) := rfl

theorem lift_zero (g u) : D.lift g u 0=g := by simp [lift,D.zero]

theorem add_lift (g u i j x) :
    (D.lift g u i).val ((D.T j).val x)=(D.T (u*j)).val ((D.lift g u (i+j)).val x) := by
  rw [D.lift_at,D.lift_at,D.shift_shift,D.shift_shift,
    show u*j+ -(u*(i+j))= -(u*i) by ring]

variable {g : GroupOf G} {u : ZMod p}
theorem lift_value (s : D.slope g u) (i x) : D.f ((D.lift g u i).val x)=D.f (g.val x) := by
  have w := s x ((D.T i).val x)
  rw [D.raise,add_sub_cancel_left] at w
  rw [D.lift_at,D.raise,←w]
  ring

theorem quotient_mem (s : D.slope g u) (i j) :
    (D.lift g u j)⁻¹ * D.lift g u i ∈ D.K := by
  intro x
  let a := D.lift g u j
  let b := D.lift g u i
  have l (z) : D.f (a.val z)=D.f (b.val z) :=
    (D.lift_value s j z).trans (D.lift_value s i z).symm
  obtain ⟨w,t,n,r⟩ := D.affine a
  let : Fact p.Prime := ⟨D.prime⟩
  change D.f (a.val.symm (b.val x))=D.f x
  apply mul_left_cancel₀ n
  apply add_right_cancel (b:=t)
  rw [← r,← r,a.val.apply_symm_apply,l]

theorem lift_block (s : D.slope g u) (i x) : D.B (g.val x) ((D.lift g u i).val x) := by
  have w := D.quotient_mem s i 0
  rw [D.lift_zero] at w
  have a := D.pass g (D.hold x _ w)
  change D.B _ (g.val (g.val.symm ((D.lift g u i).val x))) at a
  rwa [g.val.apply_symm_apply] at a

theorem repeat_lift (s : D.slope g u) (x : W) :
    ∃ i j, i≠j ∧ ∀ y, D.N x=D.N y → (D.lift g u i).val y=(D.lift g u j).val y := by
  let : Fact p.Prime := ⟨D.prime⟩
  let F (i : ZMod p) (v : D.Block x) : D.Block (g.val x) :=
    ⟨(D.lift g u i).val v.val,D.trans (D.pass g v.property) (D.lift_block s i _)⟩
  have size : Fintype.card (D.Block x → D.Block (g.val x)) < Fintype.card (ZMod p) := by
    rw [Fintype.card_fun,ZMod.card]
    exact ((Nat.pow_le_pow_left (D.bound _) _).trans (Nat.pow_le_pow_right
      (by decide : 0<16) (D.bound _))).trans_lt D.large
  obtain ⟨i,j,n,e⟩ := Fintype.exists_ne_map_eq_of_card_lt F size
  have k : (D.lift g u j)⁻¹ * D.lift g u i ∈ D.N x := by
    refine ⟨D.quotient_mem s i j,fun y v => ?_⟩
    exact (D.lift g u j).val.symm_apply_eq.mpr
      (congrArg (fun z : D.Block (g.val x) => z.val) (congrFun e ⟨y,v⟩))
  refine ⟨i,j,n,fun y t => ?_⟩
  rw [t] at k
  exact (D.lift g u j).val.symm_apply_eq.mp (k.2 y (D.self _))

end NutPrime.Deck
end
end

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

theorem full_period {Y : Type} [Fact p.Prime] (F : ZMod p → Y) {i j} (n : i≠j)
    (step : ∀ z, F (i+z)=F (j+z)) (x y) : F x=F y := by
  have t (z) : F ((i-j)+z)=F z := by
    simpa only [sub_add_cancel,show i+(z-j)=i-j+z by ring,add_sub_cancel] using step (z-j)
  have f (k : ℕ) : F ((k:ZMod p)*(i-j)+y) = F y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_comm _ (1:ZMod p),add_mul,one_mul,add_assoc,t,ih]
  simpa only [ZMod.natCast_zmod_val,div_mul_cancel₀ _ (sub_ne_zero.mpr n),sub_add_cancel]
    using f ((x-y)/(i-j)).val

theorem interchange {g u} (s : D.slope g u) {i j} (x)
    (eq : D.N ((D.T i).val x)=D.N ((D.T j).val x)) :
    (D.lift g u i).val x=(D.lift g u j).val x := by
  by_cases n : i=j
  · rw [n]
  let : Fact p.Prime := ⟨D.prime⟩
  have t (z) : D.N ((D.T (i+z)).val x)=D.N ((D.T (j+z)).val x) := by
    have h := D.map_eq (D.T z) eq
    rwa [D.shift_shift,D.shift_shift,add_comm z i,add_comm z j] at h
  have all (z) : D.N x=D.N ((D.T z).val x) := by
    have h := full_period (fun i => D.N ((D.T i).val x)) n t 0 z
    rw [D.taut] at h
    exact h
  obtain ⟨a,b,d,h⟩ := D.repeat_lift s x
  refine full_period (fun v => (D.lift g u v).val x) d (fun z => ?_) i j
  have r := h _ (all z)
  rw [D.add_lift,D.add_lift] at r
  exact (D.T (u*z)).val.injective r

end NutPrime.Deck
end
end

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

/-- The family of kernels obtained by translating a vertex. -/
def around (v : W) := Set.range (fun i => D.N ((D.T i).val v))

theorem own (v : W) : D.N v ∈ D.around v := ⟨0,by simp only [D.taut]⟩

theorem same_set {v w} (h : D.N v=D.N w) : D.around v=D.around w :=
  congrArg Set.range (funext (fun i => D.map_eq (D.T i) h))

theorem shifted (i) (v) : D.around ((D.T i).val v)=D.around v := by
  ext a
  constructor
  · rintro ⟨j,rfl⟩; exact ⟨j+i,by simp only [D.shift_shift]⟩
  rintro ⟨j,rfl⟩
  exact ⟨j-i,by simp only [D.shift_shift,sub_add_cancel]⟩

theorem select [D.Slim] {x y : W} (e : G.Adj x y) :
    ∃ z : W → ZMod p,
      D.N ((D.T (z x)).val x)=D.N x ∧ D.N ((D.T (z y)).val y)=D.N y ∧
      ∀ v w, D.C.c v=D.C.c w → D.around v=D.around w →
      D.N ((D.T (z v)).val v)=D.N ((D.T (z w)).val w) := by
  let key := fun i => if i=D.C.c x then D.N x else D.N y
  have kx : key (D.C.c x)=D.N x := by simp [key]
  have ky : key (D.C.c y)=D.N y := by
    unfold key;split
    · next h => exact D.linked ⟨h.symm,e⟩
    rfl
  have sel (i) (S : Set (Subgroup (GroupOf G))) (h : S.Nonempty) :
      ∃ q∈S, key i∈S → q=key i := by
    by_cases a : key i∈S
    · exact ⟨_,a,fun _ => rfl⟩
    obtain ⟨q,b⟩ := h
    exact ⟨q,b,fun w => (a w).elim⟩
  choose F m f using sel
  have t (v) : (D.around v).Nonempty := ⟨_,D.own v⟩
  have choose_v (v) : ∃ i, D.N ((D.T i).val v)=F (D.C.c v) (D.around v) (t v) :=
    m (D.C.c v) (D.around v) (t v)
  choose z h using choose_v
  have base (v) (w : key (D.C.c v)=D.N v) : D.N ((D.T (z v)).val v)=D.N v := by
    rw [h,f _ _ _ (by rw [w]; exact D.own _),w]
  refine ⟨z,base x kx,base y ky,fun v w u b => ?_⟩
  rw [h,h]
  congr 1

end NutPrime.Deck
end
end

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

/-- Every two edges with matching colours lie in a common orbit already under
automorphisms that preserve the translation cells. -/
def Realized : Prop := ∀ {x y u v}, G.Adj x y → G.Adj u v →
    D.C.c x=D.C.c u → D.C.c y=D.C.c v →
    ∃ (g : GroupOf G) (a : ZMod p), a≠0 ∧
      (∀ (b : ZMod p) (z : W), g.val ((D.T b).val z) = (D.T (a*b)).val (g.val z)) ∧
      ((g.val x=u ∧ g.val y=v) ∨ (g.val x=v ∧ g.val y=u))

end NutPrime.Deck
end
end

section
/-! Use the zero-level representatives as labels for the translation cells. -/
noncomputable section
open Nut19 NutDensity NutBlocks Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

abbrev Row (i : Fin 2) := ZMod p × D.Level i 0

def place (i : Fin 2) (x : D.Row i) := (D.T x.1).val x.2.val

theorem place_colour (i : Fin 2) (x : D.Row i) : D.C.c (D.place i x) = i :=
  (D.colour (D.T x.1) x.2.val).trans x.2.property.1

theorem place_zero (i : Fin 2) (x : D.Level i 0) : D.place i (0,x) = x.val :=
  congrArg (fun g : GroupOf G => g.val x.val) D.zero

theorem place_inj (i : Fin 2) : Function.Injective (D.place i) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  change (D.T a).val x.val = (D.T b).val y.val at h
  have t := congrArg D.f h
  rw [D.raise,D.raise,x.property.2,y.property.2,zero_add,zero_add] at t
  subst b
  exact Prod.ext rfl (Subtype.ext ((D.T a).val.injective h))

theorem shift_add (a b : ZMod p) (x : W) :
    (D.T (a+b)).val x = (D.T a).val ((D.T b).val x) :=
  congrArg (fun g : GroupOf G => g.val x) (D.add a b)

def sideIso (i : Fin 2) : D.Row i ≃ D.C.Part i :=
  Equiv.ofBijective (fun x => ⟨D.place i x,D.place_colour i x⟩) (by
    refine ⟨fun _ _ h => D.place_inj i (congrArg Subtype.val h),fun y => ?_⟩
    let x : D.Level i 0 := ⟨(D.T (-D.f y.val)).val y.val,
      (D.colour (D.T (-D.f y.val)) y.val).trans y.property,by rw [D.raise,add_neg_cancel]⟩
    refine ⟨(D.f y.val,x),Subtype.ext ?_⟩
    change (D.T (D.f y.val)).val ((D.T (-D.f y.val)).val y.val) = y.val
    rw [← D.shift_add,add_neg_cancel]
    exact congrArg (fun g : GroupOf G => g.val y.val) D.zero)

def cellBoard : Board (ZMod p) (D.Level 0 0) (D.Level 1 0) where
  L x y := G.Adj (D.place 0 x) (D.place 0 y)
  R x y := G.Adj (D.place 1 x) (D.place 1 y)
  C x y := G.Adj (D.place 0 x) (D.place 1 y)
  ls := fun h => h.symm
  rs := fun h => h.symm
  li _ := G.loopless.irrefl _
  ri _ := G.loopless.irrefl _

def cellIso : D.cellBoard.graph ≃g G where
  toEquiv := ((D.sideIso 0).sumCongr (D.sideIso 1)).trans (D.C.both 0 1 (by decide))
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · exact Iff.rfl
    · exact Iff.rfl
    · exact G.adj_comm (D.place 1 x) (D.place 0 y)
    exact Iff.rfl

def onSide (i : Fin 2) (g : GroupOf G) : Equiv.Perm (D.Row i) :=
  (D.sideIso i).trans ((D.C.perm i (iso g)).trans (D.sideIso i).symm)

theorem onSide_at (i : Fin 2) (g : GroupOf G) (x : D.Row i) :
    D.place i (D.onSide i g x) = g.val (D.place i x) :=
  congrArg Subtype.val ((D.sideIso i).apply_symm_apply (D.C.perm i (iso g) (D.sideIso i x)))

/-- The label after a normalizing automorphism is independent of the
translation coordinate. Surjectivity on the side then gives a permutation
of its finite set of labels. -/
theorem onCells (i : Fin 2) {g : GroupOf G} {a : ZMod p}
    (t : ∀ b z, g.val ((D.T b).val z) = (D.T (a*b)).val (g.val z)) :
    ∃ f : Board.FibrePerm (ZMod p) (D.Level i 0), Board.blocks f ∧
      ∀ x, D.place i (f.1 x) = g.val (D.place i x) := by
  let label := fun y : D.Level i 0 => (D.onSide i g (0,y)).2
  have ind (x : D.Row i) : (D.onSide i g x).2 = label x.2 := by
    let y := D.onSide i g (0,x.2)
    have eq : D.onSide i g x = (a*x.1+y.1,y.2) := by
      apply D.place_inj i
      change D.place i (D.onSide i g x) = (D.T (a*x.1+y.1)).val y.2.val
      rw [D.shift_add]
      change D.place i (D.onSide i g x) = (D.T (a*x.1)).val (D.place i (D.onSide i g (0,x.2)))
      rw [D.onSide_at,D.onSide_at,D.place_zero]
      exact t _ _
    rw [eq]
  have onto : Function.Surjective label := by
    intro y
    obtain ⟨x,h⟩ := (D.onSide i g).surjective (0,y)
    exact ⟨x.2,(ind x).symm.trans (congrArg Prod.snd h)⟩
  exact ⟨(D.onSide i g,Equiv.ofBijective label (Finite.surjective_iff_bijective.mp onto)),
    ind,D.onSide_at i g⟩

end NutPrime.Deck
end
end

section
/-! Pull the real kernel and both full automorphism orbit counts back
through an isomorphism of the physical graphs. -/
noncomputable section
open Nut19 Classical
namespace NutPrime.Deck.Transport
variable {X Y Z : Type} {H : SimpleGraph X} {G : SimpleGraph Y} {J : SimpleGraph Z}

theorem kernel [Fintype X] [Fintype Y] (e : H ≃g G) {v : Y → ℝ} (h : InAdjKernel G v) :
    InAdjKernel H (fun x => v (e x)) := by
  intro x
  apply Eq.trans _ (h (e x))
  exact Fintype.sum_equiv e.toEquiv _ _ fun y => by
    simp only [show e.toEquiv y = e y from rfl,e.map_rel_iff]

theorem nut [Fintype X] [Fintype Y] (e : H ≃g G) (h : IsNut G) : IsNut H := by
  obtain ⟨⟨y⟩,v,nz,span⟩ := h
  refine ⟨⟨e.symm y⟩,fun x => v (e x),fun x => nz (e x),fun w => ⟨?_,?_⟩⟩
  · intro a
    obtain ⟨c,t⟩ := (span _).mp (kernel e.symm a)
    exact ⟨c,fun x => by simpa only [e.symm_apply_apply] using t (e x)⟩
  rintro ⟨c,t⟩
  have a := kernel e ((span (fun y => c*v y)).mpr ⟨c,fun _ => rfl⟩)
  rw [show w = fun x => c*v (e x) from funext t]
  exact a

theorem vertices {k : ℕ} (e : H ≃g G) (h : HasVertexOrbits G k) :
    HasVertexOrbits H k := by
  obtain ⟨c,on,eq⟩ := h
  refine ⟨fun x => c (e x),on.comp e.surjective,fun x y => (eq (e x) (e y)).trans ⟨?_,?_⟩⟩
  · rintro ⟨g,t⟩
    refine ⟨(e.trans g).trans e.symm,?_⟩
    change e.symm (g (e x)) = y
    rw [t,e.symm_apply_apply]
  rintro ⟨g,t⟩
  refine ⟨(e.symm.trans g).trans e,?_⟩
  change e (g (e.symm (e x))) = e y
  rw [e.symm_apply_apply,t]

theorem compose (e : H ≃g G) (f : G ≃g J) (d : H.edgeSet) :
    SimpleGraph.Iso.mapEdgeSet (e.trans f) d = f.mapEdgeSet (e.mapEdgeSet d) := by
  obtain ⟨d,hd⟩ := d
  induction d using Sym2.inductionOn with
  | _ i j => rfl

theorem edges {k : ℕ} (e : H ≃g G) (h : HasEdgeOrbits G k) : HasEdgeOrbits H k := by
  obtain ⟨c,on,eq⟩ := h
  have back (d : H.edgeSet) : e.symm.mapEdgeSet (e.mapEdgeSet d) = d :=
    e.mapEdgeSet.symm_apply_apply d
  refine ⟨fun d => c (e.mapEdgeSet d),on.comp e.mapEdgeSet.surjective,
    fun x y => (eq (e.mapEdgeSet x) (e.mapEdgeSet y)).trans ⟨?_,?_⟩⟩
  · rintro ⟨g,t⟩
    exact ⟨(e.trans g).trans e.symm,by rw [compose,compose,t,back]⟩
  rintro ⟨g,t⟩
  exact ⟨(e.symm.trans g).trans e,by rw [compose,compose,back,t]⟩

end NutPrime.Deck.Transport
end
end

section
/-! The selected automorphisms supply the pattern. The graph isomorphism
transfers the nut condition and the orbits under the full automorphism group. -/
noncomputable section
open Nut19 NutDensity NutBlocks Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

theorem cellMotion {g : GroupOf G} {a : ZMod p}
    (t : ∀ b z, g.val ((D.T b).val z) = (D.T (a*b)).val (g.val z)) :
    ∃ f w, D.cellBoard.Motion f w ∧
      (∀ x y, g.val (D.place 0 x)=D.place 0 y → f.1 x=y) ∧
      (∀ x y, g.val (D.place 1 x)=D.place 1 y → w.1 x=y) := by
  obtain ⟨f,hf,ef⟩ := D.onCells 0 (g:=g) (a:=a) t
  obtain ⟨w,hw,ew⟩ := D.onCells 1 (g:=g) (a:=a) t
  refine ⟨f,w,⟨hf,hw,?_,?_,?_⟩,
    fun x _ e => D.place_inj 0 ((ef x).trans e),fun x _ e => D.place_inj 1 ((ew x).trans e)⟩
  · intro x y
    change G.Adj (D.place 0 (f.1 x)) (D.place 0 (f.1 y)) ↔ _
    rw [ef,ef]
    exact g.property _ _
  · intro x y
    change G.Adj (D.place 1 (w.1 x)) (D.place 1 (w.1 y)) ↔ _
    rw [ew,ew]
    exact g.property _ _
  intro x y
  change G.Adj (D.place 0 (f.1 x)) (D.place 1 (w.1 y)) ↔ _
  rw [ef,ew]
  exact g.property _ _

theorem cellPattern (o : Odd (Fintype.card W)) (h : D.Realized) : D.cellBoard.Pattern := by
  have near (x : W) (i : Fin 2) : ∃ y, G.Adj x (D.place i y) := by
    obtain ⟨z,e⟩ := Colours.neighbour x (neighbours D.C o D.nut x i)
    obtain ⟨y,rfl⟩ := (D.sideIso i).surjective z
    exact ⟨y,e⟩
  have inside (i : Fin 2) : ∃ x y, G.Adj (D.place i x) (D.place i y) := by
    obtain ⟨z⟩ := D.C.full i
    exact ⟨(D.sideIso i).symm z,near _ i⟩
  refine ⟨⟨inside 0,?_⟩,⟨inside 1,?_⟩,fun x => near (D.place 0 x) 1,?_,?_⟩
  · intro x y u v e d
    obtain ⟨g,a,_,t,pair⟩ := h e d ((D.place_colour 0 x).trans (D.place_colour 0 u).symm)
      ((D.place_colour 0 y).trans (D.place_colour 0 v).symm)
    obtain ⟨f,w,m,l,_⟩ := D.cellMotion (g:=g) (a:=a) t
    exact ⟨f,w,m,pair.imp (fun e => ⟨l _ _ e.1,l _ _ e.2⟩) (fun e => ⟨l _ _ e.1,l _ _ e.2⟩)⟩
  · intro x y u v e d
    obtain ⟨g,a,_,t,pair⟩ := h e d ((D.place_colour 1 x).trans (D.place_colour 1 u).symm)
      ((D.place_colour 1 y).trans (D.place_colour 1 v).symm)
    obtain ⟨f,w,m,_,r⟩ := D.cellMotion (g:=g) (a:=a) t
    exact ⟨w,f,m.rev,pair.imp (fun e => ⟨r _ _ e.1,r _ _ e.2⟩) (fun e => ⟨r _ _ e.1,r _ _ e.2⟩)⟩
  · intro y
    obtain ⟨x,e⟩ := near (D.place 1 y) 0
    exact ⟨x,e.symm⟩
  intro x y u v e d
  obtain ⟨g,a,_,t,pair⟩ := h e d ((D.place_colour 0 x).trans (D.place_colour 0 u).symm)
    ((D.place_colour 1 y).trans (D.place_colour 1 v).symm)
  obtain ⟨f,w,m,l,r⟩ := D.cellMotion (g:=g) (a:=a) t
  rcases pair with ⟨b,c⟩|⟨b,_⟩
  · exact ⟨f,w,m,l _ _ b,r _ _ c⟩
  have bad := D.colour g (D.place 0 x)
  rw [b,D.place_colour,D.place_colour] at bad
  contradiction

theorem realized_admits (o : Odd (Fintype.card W)) (vo : HasVertexOrbits G 2)
    (ed : HasEdgeOrbits G 3) (h : D.Realized) : NutBlocks.admits p := by
  let : Fact p.Prime := ⟨D.prime⟩
  refine ⟨ZMod p,D.Level 0 0,D.Level 1 0,inferInstance,inferInstance,inferInstance,
    ZMod.card p,?_,?_,?_,D.cellBoard,D.cellPattern o h,Transport.nut D.cellIso D.nut,
    Transport.vertices D.cellIso vo,Transport.edges D.cellIso ed⟩
  · rw [D.cards]; exact D.law.positive _
  · rw [D.cards]; exact D.law.positive _
  rw [D.cards,D.cards]
  exact D.size

end NutPrime.Deck
end
end

section
noncomputable section
open Nut19 NutDensity NutBlocks Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

variable {g : GroupOf G} {u : ZMod p}

theorem combine_local [D.Slim] {x y} (e : G.Adj x y) (s : D.slope g u) :
    ∃ j : GroupOf G,
      (∀ (b : ZMod p) (w : W), j.val ((D.T b).val w) = (D.T (u*b)).val (j.val w)) ∧
      j.val x=g.val x ∧ j.val y=g.val y := by
  obtain ⟨z,ex,ey,common⟩ := D.select e
  let h := fun v => (D.lift g u (z v)).val v
  have block (v) : D.B (g.val v) (h v) := D.lift_block s _ _
  have col (v) : D.C.c (h v)=D.C.c v := D.colour _ _
  have force {v w} (c : D.C.c v=D.C.c w) (k : D.N v=D.N w) :
      h w = (D.lift g u (z v)).val w := by
    apply D.interchange s w
    rw [←D.map_eq (D.T (z v)) k]
    exact common w v c.symm (D.same_set k.symm)
  have inject : Function.Injective h := by
    intro v w a
    have b := (D.passes g v w).mpr (D.trans (block v) (D.sym (a.symm ▸ block w)))
    rw [force (D.bc b) (D.equal b)] at a
    exact (D.lift g u (z v)).val.injective a
  have rel (v w) : G.Adj (h v) (h w) ↔ G.Adj v w := by
    by_cases c : D.C.c v=D.C.c w
    · constructor
      · intro a
        have l := D.linked (x:=h v) (y:=h w) ⟨by rw [col,col,c],a⟩
        rw [←D.equal (block v),←D.equal (block w)] at l
        have k : D.N v=D.N w := by simpa using D.map_eq g⁻¹ l
        rw [force c k] at a
        exact ((D.lift g u (z v)).property _ _).mp a
      intro a
      rw [force c (D.linked ⟨c,a⟩)]
      exact ((D.lift g u (z v)).property _ _).mpr a
    have t : D.C.c (g.val v)≠D.C.c (g.val w) := by rwa [D.colour,D.colour]
    exact (D.cross t (block v) (block w)).trans (g.property _ _)
  let j : GroupOf G := ⟨Equiv.ofBijective h ⟨inject,Finite.surjective_of_injective inject⟩,rel⟩
  have at_base (v) (a : D.N ((D.T (z v)).val v)=D.N v) : h v=g.val v := by
    have l := D.interchange s (i:=z v) (j:=0) v (by rwa [D.taut])
    rwa [D.lift_zero] at l
  refine ⟨j,?_,at_base x ex,at_base y ey⟩
  intro b v
  let w := (D.T b).val v
  have t := common w v (D.colour _ _) (D.shifted b v)
  change D.N ((D.T (z w)).val ((D.T b).val v)) = _ at t
  rw [D.shift_shift] at t
  have r := D.interchange s v t
  change (D.lift g u (z w)).val ((D.T b).val v)=(D.T (u*b)).val ((D.lift g u (z v)).val v)
  rw [D.add_lift,r]

theorem realization [D.Slim] : D.Realized := by
  intro x y v w a b c d
  obtain ⟨g,t⟩ := D.three a b c d
  obtain ⟨u,n,s⟩ := D.slopes (elem g)
  obtain ⟨j,e,k,l⟩ := D.combine_local a s
  exact ⟨j,u,n,e,by rw [k,l];exact t⟩

include D in
theorem recovered [D.Slim] (o : Odd (Fintype.card W)) (vo : HasVertexOrbits G 2)
    (ed : HasEdgeOrbits G 3) : NutBlocks.admits p :=
  D.realized_admits o vo ed D.realization

end NutPrime.Deck
end
end

section
/-! A forced split, even when 13 divides p-1. -/
open NutInc NutBlocks
namespace NutPrime.Sharp
private def budget : ℕ := 2^4*3^2*5*7

private theorem budget_dvd {m t : ℕ} (a : 0 < m) (b : 0 < t) (sum : m+t=17) :
    m ≠ 13 → t ≠ 13 → m*t ∣ 11*budget := by
  have f : m ≤ 16 := by omega
  rw [show t=17-m by omega]
  interval_cases m <;> decide

private theorem factor {p : ℕ} (prime : p.Prime) (l : 17 < p)
    (odd : Odd p) (h : sparse p) :
    ∃ w, p*(p-1) = 2*w ∧ Nat.Coprime budget (w^2) := by
  obtain ⟨_,d,g,j,k⟩ := h
  obtain ⟨u,r⟩ := odd
  have he : p-1 = 2*u := by omega
  refine ⟨p*u,by rw [he]; ring,?_⟩
  have aux (q : ℕ) (pq : q.Prime) (sq : q ≤ 13) (no : ¬q ∣ u) :
      Nat.Coprime q (p*u) := by
    have kp : Nat.Coprime p q := prime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt pq.pos (by omega))
    exact kp.symm.mul_right (pq.coprime_iff_not_dvd.mpr no)
  have a := aux 2 Nat.prime_two (by decide) (by omega)
  have b := aux 3 Nat.prime_three (by decide) (by omega)
  have c := aux 5 Nat.prime_five (by decide) (by omega)
  have e := aux 7 (by decide) (by decide) (by omega)
  exact ((((a.pow_left 4).mul_left (b.pow_left 2)).mul_left c).mul_left e).pow_right 2

theorem smaller {m t p r s : ℕ} (a : 0 < m) (b : 0 < t) (sum : m+t=17)
    (prime : p.Prime) (l : 17 < p) (odd : Odd p) (h : sparse p)
    (ne : m≠13) (nt : t≠13) (e : m*t ∣ r*s*(p*(p-1))^2) :
    m*t ∣ r*s*44 := by
  obtain ⟨w,eq,c⟩ := factor prime l odd h
  have x : m*t ∣ (r*s*44)*budget := by
    apply dvd_trans (budget_dvd a b sum ne nt)
    exact ⟨r*s*4,by ring⟩
  have y : m*t ∣ (r*s*44)*w^2 := by
    apply dvd_trans e
    exact ⟨11,by rw [eq]; ring⟩
  simpa only [Nat.gcd_mul_left,c.gcd_eq_one,mul_one] using Nat.dvd_gcd x y

theorem forced13 {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [Nonempty I] [Nonempty A] [Nonempty B] {p : ℕ} [Fact p.Prime]
    {D : Board I A B} (pat : D.Pattern) (nut : Nut19.IsNut D.graph)
    (hi : Fintype.card I=p) (sum : Fintype.card A + Fintype.card B=17) (l : 17<p)
    (odd : Odd p) (h : sparse p) : Fintype.card A=13 ∨ Fintype.card B=13 := by
  have a := Fintype.card_pos (α:=A)
  have b := Fintype.card_pos (α:=B)
  have prime := (Fact.out : p.Prime)
  by_contra! ne
  have cop : Nat.Coprime (Fintype.card A) (Fintype.card B) := by
    rw [← Nat.coprime_add_self_left,sum]
    exact (show Nat.Prime 17 by decide).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt b (by omega))
  have o : Odd (Fintype.card (V I A B)) := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,← mul_add,hi,sum]
    exact odd.mul (by decide)
  obtain ⟨r,s,sr,fr,ss,fs,e⟩ := Board.primeBound pat nut o hi (by omega) (by omega) cop
  exact no_pair a b sum (sr.admissible_degree fr) (ss.admissible_degree fs)
    (smaller a b sum prime l odd h ne.1 ne.2 e)

end NutPrime.Sharp
end

section
noncomputable section
open Nut19 NutInc NutBlocks NutDensity Finset Classical
namespace NutPrime.Sharp
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] {D : Board I A B}

def halfBound (D : Board I A B) (d : ℕ) :=
  ∀ x, count (D.L x)+count (D.C x) ≤ d

theorem halves {d : ℕ} (width : within D.graph d) : halfBound D d ∧ halfBound D.rev d := by
  constructor
  · intro x
    have h := width (.inl x)
    rw [count.sum,Fintype.sum_sum_type] at h
    rw [count.sum,count.sum]
    exact h
  intro x
  have h := width (.inr x)
  rw [count.sum,Fintype.sum_sum_type,add_comm] at h
  rw [count.sum,count.sum]
  exact h

omit [Fintype B] in
theorem inside_even (h : D.Pattern) (o : Odd (Fintype.card (I × A))) (x : I × A) :
    Even (count (D.L x)) := by
  let L : SimpleGraph (I × A) := ⟨D.L,⟨fun _ _ a => D.ls a⟩,⟨D.li⟩⟩
  apply degree_even (G:=L) o
  intro y
  obtain ⟨u,v,m,e⟩ := h.trans x y
  refine count.relabel u.1.symm ?_
  intro z
  change D.L x (u.1.symm z) ↔ D.L y z
  rw [← e,← m.left x (u.1.symm z),u.1.apply_symm_apply]

variable [Nonempty I] [Nonempty A] [Nonempty B] {p d : ℕ}

theorem width13 (h : D.Pattern) (nut : IsNut D.graph)
    (hi : Fintype.card I = p) (prime : p.Prime) (l : 17<p)
    (m : Fintype.card A=13) (t : Fintype.card B=4)
    (left : halfBound D d) (right : halfBound D.rev d) : 26≤d := by
  have op := prime.odd_of_ne_two (by omega)
  have od : Odd (Fintype.card (I × A)) := by
    rw [Fintype.card_prod,hi,m]
    exact op.mul (by decide)
  have all : Odd (Fintype.card (V I A B)) := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,← mul_add,hi,m,t]
    exact op.mul (by decide)
  obtain ⟨c,u⟩ := h.uniform (by
    rw [Fintype.card_prod,hi,m,t]
    exact (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).mul_left
      (by decide))
  obtain ⟨b,v⟩ := h.rev.uniform (by
    rw [Fintype.card_prod,hi,m,t]
    exact (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).mul_left
      (by decide))
  obtain rfl : c=b := u.eq v
  obtain ⟨pos,_⟩ := Board.proper h nut all u v
  obtain ⟨x⟩ := (inferInstance : Nonempty (I × A))
  obtain ⟨y⟩ := (inferInstance : Nonempty (I × B))
  have e := Board.balance h nut all u v x y
  rw [m,t] at e
  have lo : 0 < count (D.L x)*count (D.R y) := by rw [e]; positivity
  have a := Nat.pos_of_mul_pos_right lo
  have b := Nat.pos_of_mul_pos_left lo
  have k := left x
  have j := right y
  rw [u.total,t] at k
  rw [v.total,m] at j
  change count (D.R y)+13*c≤d at j
  have par := Nat.even_iff.mp (inside_even h od x)
  have dvd : 13 ∣ count (D.L x)*count (D.R y) := by
    rw [e]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rcases (show Nat.Prime 13 by decide).dvd_mul.mp dvd with w|w <;> omega

theorem lower [Fact p.Prime] (pat : D.Pattern) (nut : IsNut D.graph)
    (hi : Fintype.card I=p) (sum : Fintype.card A + Fintype.card B=17) (l : 17<p)
    (h : sparse p) (width : within D.graph d) :
    (Fintype.card A=13 ∨ Fintype.card B=13) ∧ 26≤d := by
  have pr := h.1
  have eq := forced13 pat nut hi sum l (pr.odd_of_ne_two (by omega)) h
  obtain ⟨u,v⟩ := halves width
  refine ⟨eq,?_⟩
  rcases eq with a|b
  · exact width13 pat nut hi pr l a (by omega) u v
  exact width13 pat.rev (Board.revNut nut) hi pr l b (by omega) v u

end NutPrime.Sharp
end
end

section
/-! In the sparse residue classes a small-degree realization must
have the split 4p,13p and a vertex of degree at least 26. -/
noncomputable section
open Nut19 NutBlocks NutDensity Finset Classical
namespace NutPrime
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p d : ℕ}

theorem from_deck (R : Deck G p) (bad : sparse p) (o : Odd (Fintype.card W)) (width : within G d)
    (ed : HasEdgeOrbits G 3) :
    13 ∣ p-1 ∧ (Fintype.card (R.C.Part 0)=13*p ∨ Fintype.card (R.C.Part 1)=13*p) ∧ 26≤d := by
  let : Fact p.Prime := ⟨R.prime⟩
  let : R.Slim := ⟨.inl bad⟩
  have l := R.large
  have op := R.prime.odd_of_ne_two (by omega)
  have : Nonempty (R.Level 0 0) := Fintype.card_pos_iff.mp (by rw [R.cards];exact R.law.positive _)
  have : Nonempty (R.Level 1 0) := Fintype.card_pos_iff.mp (by rw [R.cards];exact R.law.positive _)
  have level : within R.cellBoard.graph d := by
    intro x
    apply le_trans _ (width (R.cellIso x))
    apply le_of_eq
    exact count.relabel R.cellIso.toEquiv (fun y => R.cellIso.map_rel_iff)
  have a := R.cellPattern o R.realization
  have b := Deck.Transport.nut R.cellIso R.nut
  obtain ⟨split,w⟩ := Sharp.lower a b (ZMod.card p)
    (by rw [R.cards,R.cards];exact R.size) (by omega) bad level
  rw [R.cards,R.cards] at split
  have yes := necessary (by omega : 3≤p) op (R.recovered o ⟨R.C.c,R.C.onto,R.C.orbit⟩ ed)
  refine ⟨?_,?_,w⟩
  · obtain ⟨pr,t,i,j,k⟩ := bad
    rcases yes with h|h|h|h|h|h|h <;> first | contradiction | omega
  rw [R.law.size,R.law.size]
  exact split.imp (fun h => by rw [h]) (fun h => by rw [h])

theorem sufficient_room (c : 8≤d) (big : 2*(2*d+1)^17<p) : 16^16 < p := by
  have h := Nat.pow_le_pow_left (by omega : 16≤2*d+1) 17
  omega

theorem obtain_deck (n : Fintype.card W=17*p) (C : Colours G)
    (nut : IsNut G) (ed : HasEdgeOrbits G 3) (width : within G d)
    (h : p.Prime) (c : 8≤d) (big : 2*(2*d+1)^17<p) :
    Odd (Fintype.card W) ∧ ∃ R : Deck G p, R.C=C := by
  let : Fact p.Prime := ⟨h⟩
  have l := sufficient_room c big
  have o : Odd (Fintype.card W) := by
    rw [n]
    exact (by decide : Odd 17).mul (h.odd_of_ne_two (by omega))
  obtain ⟨I,finI,T,f,_,a,w⟩ := poly_quotient C n o nut width (by omega) big
  obtain ⟨m,b⟩ := get_levels a w C
  let R : Deck G p :=
    { C := C, f := f, m := m, size := b.total n, law := b, nut := nut,
      three := three C o nut ed, T := fun t => elem (T.shift t),
      zero := Subtype.ext (Equiv.ext (T.zero)),
      add := fun i j => Subtype.ext (Equiv.ext fun v =>
        show T.shift (i+j) v=T.shift i (T.shift j v) by rw [T.add,add_comm]),
      raise := fun i x => by
        change f (T.shift i x)=f x+i
        rw [a,mul_one],
      large := l, prime := h }
  exact ⟨o,R,rfl⟩

theorem sparse_forces (n : Fintype.card W=17*p) (C : Colours G)
    (nut : IsNut G) (ed : HasEdgeOrbits G 3) (width : within G d)
    (h : sparse p) (c : 8≤d) (big : 2*(2*d+1)^17<p) :
    13 ∣ p-1 ∧ (Fintype.card (C.Part 0)=13*p ∨ Fintype.card (C.Part 1)=13*p) ∧ 26≤d := by
  obtain ⟨o,R,rfl⟩ := obtain_deck n C nut ed width h.1 c big
  exact from_deck R h o width ed

theorem large_necessary (c : 8≤d) (big : 2*(2*d+1)^17<p)
    (v : boundedOrder (17*p) d) : allowed p := by
  by_contra no
  unfold allowed at no
  push Not at no
  obtain ⟨b,_,u,r,t,w,z⟩ := no
  obtain ⟨W,fin,n,G,nut,⟨i,j,k⟩,ed,maxD⟩ := v
  exact z (sparse_forces n ⟨i,j,k⟩ nut ed maxD ⟨b,u,r,t,w⟩ c big).1

theorem no25 (h : sparse p) (big : 2*(2*25+1)^17<p) : ¬ boundedOrder (17*p) 25 := by
  rintro ⟨W,fin,n,G,nut,⟨i,j,k⟩,ed,maxD⟩
  have := (sparse_forces n ⟨i,j,k⟩ nut ed maxD h (by decide) big).2.2
  omega

end NutPrime
end
end
