module

public import Lemma032.NutOrderSeventeen

@[expose] public section

section
/-! The intrinsic partition condition, before choosing any coordinates. -/
noncomputable section
open Nut19 NutPrime NutDensity Classical
open scoped Sym2
namespace NutBlocks

variable {W J : Type} {G : SimpleGraph W}

/-- An automorphism permutes the cells of a partition. -/
def preservesCells (a : W → J) (g : G ≃g G) :=
  ∃ f : Equiv.Perm J, ∀ x, a (g x) = f (a x)

/-- The cells lie inside vertex orbits. Every vertex or undirected edge
image under the full group is also realized by a cell-permuting symmetry.
The two witnesses in the last conjunction may differ. -/
def onGraph [Fintype W] (G : SimpleGraph W) (n : ℕ) :=
  ∃ (J : Type) (_ : Fintype J) (a : W → J), Fintype.card J = 17 ∧
    (∀ j, Nat.card {x // a x=j} = n) ∧
    (∀ x y, a x=a y → ∃ g : G ≃g G, g x=y) ∧
    ∀ g : G ≃g G, (∀ x, ∃ h : G ≃g G, preservesCells a h ∧ h x=g x) ∧
      ∀ x y, G.Adj x y → ∃ h : G ≃g G, preservesCells a h ∧ s(h x,h y)=s(g x,g y)

def partitioned (n : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W), Fintype.card W=17*n ∧
    ∃ G : SimpleGraph W, IsNut G ∧ HasVertexOrbits G 2 ∧ HasEdgeOrbits G 3 ∧ onGraph G n

def partitionedCap (n d : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W), Fintype.card W=17*n ∧
    ∃ G : SimpleGraph W, IsNut G ∧ HasVertexOrbits G 2 ∧ HasEdgeOrbits G 3 ∧
      onGraph G n ∧ within G d

namespace Board
variable {I A B : Type} {D : Board I A B}

def cell : V I A B → A ⊕ B
  | .inl x => .inl x.2
  | .inr x => .inr x.2

theorem Motion.cells {u : FibrePerm I A} {v : FibrePerm I B} (w : D.Motion u v) :
    preservesCells cell w.iso := by
  refine ⟨u.2.sumCongr v.2,?_⟩
  rintro (x|x)
  · exact congrArg Sum.inl (w.first x)
  · exact congrArg Sum.inr (w.second x)

theorem Pattern.cell_move (h : D.Pattern) {x y : V I A B}
    (e : colour x=colour y) : ∃ g : D.graph ≃g D.graph, preservesCells cell g ∧ g x=y := by
  rcases x with x|x <;> rcases y with y|y <;> simp only [colour] at e
  · obtain ⟨u,v,w,q⟩ := h.trans x y
    exact ⟨w.iso,w.cells,congrArg Sum.inl q⟩
  · contradiction
  · contradiction
  · obtain ⟨v,u,w,q⟩ := h.rev.trans x y
    exact ⟨w.rev.iso,w.rev.cells,congrArg Sum.inr q⟩

theorem Pattern.cell_edge (h : D.Pattern) {x y i j : NutBlocks.V I A B}
    (a : D.graph.Adj x y) (b : D.graph.Adj i j)
    (p : colour x = colour i) (q : colour y = colour j) :
    ∃ f : D.graph ≃g D.graph, preservesCells cell f ∧ s(f x,f y) = s(i,j) := by
  rcases x with x|x <;> rcases i with i|i <;> rcases y with y|y <;>
    rcases j with j|j <;> simp [colour] at p q
  · obtain ⟨u,v,w,g⟩ := h.left.2 (x:=x) (y:=y) (u:=i) (v:=j) a b
    refine ⟨w.iso,w.cells,(Sym2.eq.trans Sym2.rel_iff).mpr ?_⟩
    exact g.imp (fun ⟨c,d⟩ => ⟨congrArg Sum.inl c,congrArg Sum.inl d⟩)
      (fun ⟨c,d⟩ => ⟨congrArg Sum.inl c,congrArg Sum.inl d⟩)
  · obtain ⟨u,v,w,c,d⟩ := h.cross (x:=x) (y:=y) (u:=i) (v:=j) a b
    exact ⟨w.iso,w.cells,congrArg₂ Sym2.mk (congrArg Sum.inl c) (congrArg Sum.inr d)⟩
  · obtain ⟨u,v,w,c,d⟩ := h.cross (x:=y) (y:=x) (u:=j) (v:=i) a b
    exact ⟨w.iso,w.cells,congrArg₂ Sym2.mk (congrArg Sum.inr d) (congrArg Sum.inl c)⟩
  · obtain ⟨u,v,w,g⟩ := h.right.2 (x:=x) (y:=y) (u:=i) (v:=j) a b
    refine ⟨w.rev.iso,w.rev.cells,(Sym2.eq.trans Sym2.rel_iff).mpr ?_⟩
    exact g.imp (fun ⟨c,d⟩ => ⟨congrArg Sum.inr c,congrArg Sum.inr d⟩)
      (fun ⟨c,d⟩ => ⟨congrArg Sum.inr c,congrArg Sum.inr d⟩)

variable [Fintype I] [Fintype A] [Fintype B]

theorem card_cell (j : A ⊕ B) : Fintype.card {x : V I A B // cell x=j}=Fintype.card I := by
  symm
  cases j with
  | inl a =>
    refine Fintype.card_congr (Equiv.ofBijective (fun i : I =>
      (⟨.inl (i,a),rfl⟩ : {x : V I A B // cell x=.inl a})) ?_)
    refine ⟨fun i k h => congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val h)),?_⟩
    rintro ⟨(⟨i,b⟩|y),e⟩ <;> simp only [cell,Sum.inl.injEq,reduceCtorEq] at e
    · subst b; exact ⟨i,rfl⟩
  | inr b =>
    refine Fintype.card_congr (Equiv.ofBijective (fun i : I =>
      (⟨.inr (i,b),rfl⟩ : {x : V I A B // cell x=.inr b})) ?_)
    refine ⟨fun i k h => congrArg Prod.fst (Sum.inr.inj (congrArg Subtype.val h)),?_⟩
    rintro ⟨(y|⟨i,a⟩),e⟩ <;> simp only [cell,Sum.inr.injEq,reduceCtorEq] at e
    subst a; exact ⟨i,rfl⟩

theorem on_board (w : D.Witness) (size : Fintype.card A + Fintype.card B=17)
    (o : Odd (Fintype.card I)) : onGraph D.graph (Fintype.card I) := by
  have odd : Odd (Fintype.card (V I A B)) := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,← mul_add,size]
    exact o.mul (by decide)
  refine ⟨A ⊕ B,inferInstance,cell,(Fintype.card_sum ..).trans size,fun j => Nat.card_eq_fintype_card.trans (card_cell j),?_,fun g => ?_⟩
  · intro x y h
    apply w.1.move
    cases x <;> cases y <;> simp_all only [cell,colour,reduceCtorEq]
  have keep := w.1.keep odd w.2.1 g
  exact ⟨fun x => w.1.cell_move (keep x).symm,fun x y e =>
    w.1.cell_edge e (g.map_rel_iff.mpr e) (keep x).symm (keep y).symm⟩

end Board

theorem marked_partition {n d : ℕ} (o : Odd n) (h : marked n d) : partitionedCap n d := by
  obtain ⟨I,A,B,fI,fA,fB,rfl,_,_,s,D,w,z⟩ := h
  refine ⟨V I A B,inferInstance,?_,D.graph,w.2.1,w.2.2.1,w.2.2.2,Board.on_board w s o,z⟩
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,←mul_add,s,mul_comm]

end NutBlocks
end
end

section
/-! Choose coordinates on a partition of the given graph, retaining all
undirected edge motions needed to realize the three edge orbits. -/
noncomputable section
open Nut19 NutPrime NutDensity Classical
open scoped Sym2
namespace NutBlocks

structure Labelling {W : Type} (G : SimpleGraph W) (n : ℕ) (J : Type) where
  C : Colours G
  a : W → J
  size : ∀ j, Nat.card {x // a x=j}=n
  side : J → Fin 2
  mono : ∀ x, side (a x)=C.c x
  transport : ∀ {x y u v}, G.Adj x y → G.Adj u v → C.c x=C.c u → C.c y=C.c v →
    ∃ g : G ≃g G, preservesCells a g ∧ ((g x=u ∧ g y=v) ∨ (g x=v ∧ g y=u))

variable {W J : Type} {G : SimpleGraph W} {n : ℕ}

theorem label [Fintype W] (pos : 0<n) (o : Odd (Fintype.card W))
    (nut : IsNut G) (vo : HasVertexOrbits G 2) (ed : HasEdgeOrbits G 3)
    (p : onGraph G n) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card J=17 ∧ Nonempty (Labelling G n J) := by
  obtain ⟨J,fin,a,num,size,mono,T⟩ := p
  obtain ⟨c,s,r⟩ := vo
  let C : Colours G := ⟨c,s,r⟩
  have onto (j : J) : ∃ x, a x=j := by
    have pv : 0<Nat.card {x // a x=j} := pos.trans_eq (size j).symm
    obtain ⟨x,hx⟩ := Nat.card_pos_iff.mp pv |>.1.some
    exact ⟨x,hx⟩
  choose b hb using onto
  refine ⟨J,fin,num,⟨C,a,size,fun j => c (b j),fun x => (r _ _).mpr (mono _ _ (hb _)),?_⟩⟩
  intro x y u v e d l k
  obtain ⟨g,m⟩ := three C o nut ed e d l k
  obtain ⟨f,t,sym⟩ := (T g).2 x y e
  exact ⟨f,t,Sym2.eq_iff.mp (sym.trans (Sym2.eq_iff.mpr m))⟩

namespace Labelling
variable (D : Labelling G n J)

abbrev L (i : Fin 2) := {j : J // D.side j=i}
abbrev Row (i : Fin 2) := Fin n × D.L i

theorem full (i : Fin 2) : Nonempty (D.L i) := by
  obtain ⟨x,h⟩ := D.C.onto i
  exact ⟨D.a x,(D.mono x).trans h⟩

theorem card [Fintype J] : Fintype.card (D.L 0) + Fintype.card (D.L 1)=Fintype.card J := by
  rw [← Fintype.card_sum]
  refine Fintype.card_congr (Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) ?_)
  constructor
  · rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · have := a.property.symm.trans ((congrArg D.side e).trans b.property);contradiction
    · have := a.property.symm.trans ((congrArg D.side e).trans b.property);contradiction
    · exact congrArg Sum.inr (Subtype.ext e)
  intro v
  rcases show D.side v=0 ∨ D.side v=1 by omega with h|h
  · exact ⟨.inl ⟨v,h⟩,rfl⟩
  · exact ⟨.inr ⟨v,h⟩,rfl⟩

variable [Fintype W]
def coord (j : J) : Fin n ≃ {x // D.a x=j} :=
  Fintype.equivOfCardEq ((Fintype.card_fin _).trans
    ((D.size j).symm.trans Nat.card_eq_fintype_card))

def place (i : Fin 2) (x : D.Row i) := (D.coord x.2.val x.1).val

theorem place_at (i : Fin 2) (x : D.Row i) : D.a (D.place i x)=x.2.val :=
  (D.coord x.2.val x.1).property

theorem place_colour (i : Fin 2) (x : D.Row i) : D.C.c (D.place i x)=i := by
  rw [← D.mono,D.place_at,x.2.property]

theorem place_inj (i : Fin 2) : Function.Injective (D.place i) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have eq : x=y := Subtype.ext ((D.place_at i (a,x)).symm.trans
    ((congrArg D.a h).trans (D.place_at i (b,y))))
  subst y
  exact Prod.ext ((D.coord x.val).injective (Subtype.ext h)) rfl

def sideIso (i : Fin 2) : D.Row i ≃ D.C.Part i :=
  Equiv.ofBijective (fun x => ⟨D.place i x,D.place_colour i x⟩) (by
    refine ⟨fun _ _ h => D.place_inj i (congrArg Subtype.val h),fun y => ?_⟩
    let j : D.L i := ⟨D.a y.val,(D.mono _).trans y.property⟩
    let z : {x // D.a x=j.val} := ⟨y.val,rfl⟩
    exact ⟨((D.coord j.val).symm z,j),Subtype.ext (congrArg (fun x : {x // D.a x=j.val} => x.val)
      ((D.coord j.val).apply_symm_apply z))⟩)

def cellBoard : Board (Fin n) (D.L 0) (D.L 1) where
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

def onSide (i : Fin 2) (g : G ≃g G) : Equiv.Perm (D.Row i) :=
  (D.sideIso i).trans ((D.C.perm i g).trans (D.sideIso i).symm)

theorem onSide_at (i : Fin 2) (g : G ≃g G) (x : D.Row i) :
    D.place i (D.onSide i g x) = g (D.place i x) :=
  congrArg Subtype.val ((D.sideIso i).apply_symm_apply (D.C.perm i g (D.sideIso i x)))

theorem onCells [Fintype J] [NeZero n] (i : Fin 2) {g : G ≃g G} (t : preservesCells D.a g) :
    ∃ f : Board.FibrePerm (Fin n) (D.L i), Board.blocks f ∧
      ∀ x, D.place i (f.1 x) = g (D.place i x) := by
  obtain ⟨b,h⟩ := t
  let label := fun y : D.L i => (D.onSide i g (0,y)).2
  have ind (x : D.Row i) : (D.onSide i g x).2 = label x.2 := by
    apply Subtype.ext
    change (D.onSide i g x).2.val = (D.onSide i g (0,x.2)).2.val
    rw [← D.place_at,← D.place_at i (D.onSide i g (0,x.2)),D.onSide_at,D.onSide_at,h,h,
      D.place_at,D.place_at]
  have onto : Function.Surjective label := by
    intro y
    obtain ⟨x,h⟩ := (D.onSide i g).surjective (0,y)
    exact ⟨x.2,(ind x).symm.trans (congrArg Prod.snd h)⟩
  exact ⟨(D.onSide i g,Equiv.ofBijective label (Finite.surjective_iff_bijective.mp onto)),
    ind,D.onSide_at i g⟩

end Labelling
end NutBlocks
end
end

section
/-! Original graphs and their presentations with two alphabets of cells. -/
noncomputable section
open Nut19 NutPrime NutDensity Classical
namespace NutBlocks

namespace Labelling
variable {W J : Type} [Fintype W] [Fintype J] {G : SimpleGraph W} {n : ℕ}
    [NeZero n] (D : Labelling G n J)

theorem cellMotion {g : G ≃g G} (t : preservesCells D.a g) :
    ∃ f w, D.cellBoard.Motion f w ∧
      (∀ x y, g (D.place 0 x)=D.place 0 y → f.1 x=y) ∧
      (∀ x y, g (D.place 1 x)=D.place 1 y → w.1 x=y) := by
  obtain ⟨f,hf,ef⟩ := D.onCells 0 (g:=g) t
  obtain ⟨w,hw,ew⟩ := D.onCells 1 (g:=g) t
  refine ⟨f,w,⟨hf,hw,?_,?_,?_⟩,
    fun x _ e => D.place_inj 0 ((ef x).trans e),fun x _ e => D.place_inj 1 ((ew x).trans e)⟩
  · intro x y
    change G.Adj (D.place 0 (f.1 x)) (D.place 0 (f.1 y)) ↔ _
    rw [ef,ef]
    exact g.map_rel_iff
  · intro x y
    change G.Adj (D.place 1 (w.1 x)) (D.place 1 (w.1 y)) ↔ _
    rw [ew,ew]
    exact g.map_rel_iff
  intro x y
  change G.Adj (D.place 0 (f.1 x)) (D.place 1 (w.1 y)) ↔ _
  rw [ef,ew]
  exact g.map_rel_iff

theorem cellPattern (o : Odd (Fintype.card W)) (nut : IsNut G) : D.cellBoard.Pattern := by
  have near (x : W) (i : Fin 2) : ∃ y, G.Adj x (D.place i y) := by
    obtain ⟨z,e⟩ := Colours.neighbour x (neighbours D.C o nut x i)
    obtain ⟨y,rfl⟩ := (D.sideIso i).surjective z
    exact ⟨y,e⟩
  have inside (i : Fin 2) : ∃ x y, G.Adj (D.place i x) (D.place i y) := by
    obtain ⟨z⟩ := D.C.full i
    exact ⟨(D.sideIso i).symm z,near _ i⟩
  refine ⟨⟨inside 0,?_⟩,⟨inside 1,?_⟩,fun x => near (D.place 0 x) 1,?_,?_⟩
  · intro x y u v e d
    obtain ⟨g,t,pair⟩ := D.transport e d ((D.place_colour 0 x).trans (D.place_colour 0 u).symm)
      ((D.place_colour 0 y).trans (D.place_colour 0 v).symm)
    obtain ⟨f,w,m,l,_⟩ := D.cellMotion (g:=g) t
    exact ⟨f,w,m,pair.imp (fun e => ⟨l _ _ e.1,l _ _ e.2⟩) (fun e => ⟨l _ _ e.1,l _ _ e.2⟩)⟩
  · intro x y u v e d
    obtain ⟨g,t,pair⟩ := D.transport e d ((D.place_colour 1 x).trans (D.place_colour 1 u).symm)
      ((D.place_colour 1 y).trans (D.place_colour 1 v).symm)
    obtain ⟨f,w,m,_,r⟩ := D.cellMotion (g:=g) t
    exact ⟨w,f,m.rev,pair.imp (fun e => ⟨r _ _ e.1,r _ _ e.2⟩) (fun e => ⟨r _ _ e.1,r _ _ e.2⟩)⟩
  · intro y
    obtain ⟨x,e⟩ := near (D.place 1 y) 0
    exact ⟨x,e.symm⟩
  intro x y u v e d
  obtain ⟨g,t,pair⟩ := D.transport e d ((D.place_colour 0 x).trans (D.place_colour 0 u).symm)
    ((D.place_colour 1 y).trans (D.place_colour 1 v).symm)
  obtain ⟨f,w,m,l,r⟩ := D.cellMotion (g:=g) t
  rcases pair with ⟨b,c⟩|⟨b,_⟩
  · exact ⟨f,w,m,l _ _ b,r _ _ c⟩
  have bad := D.C.keep g (D.place 0 x)
  rw [b,D.place_colour,D.place_colour] at bad
  contradiction

end Labelling

theorem cells_cap {n d : ℕ} (pos : 0<n) (o : Odd n) : partitionedCap n d ↔ marked n d := by
  refine ⟨?_,marked_partition o⟩
  rintro ⟨W,fin,size,G,nut,vo,ed,h,cap⟩
  have odd : Odd (Fintype.card W) := by rw [size];exact Odd.mul (by decide) o
  obtain ⟨J,j,f,⟨D⟩⟩ := label pos odd nut vo ed h
  let : NeZero n := ⟨pos.ne'⟩
  refine ⟨Fin n,D.L 0,D.L 1,inferInstance,inferInstance,inferInstance,Fintype.card_fin _,
    Fintype.card_pos_iff.mpr (D.full 0),Fintype.card_pos_iff.mpr (D.full 1),
    D.card.trans f,D.cellBoard,⟨D.cellPattern odd nut,Deck.Transport.nut D.cellIso nut,
      Deck.Transport.vertices D.cellIso vo,Deck.Transport.edges D.cellIso ed⟩,?_⟩
  intro x
  exact (count.relabel D.cellIso.toEquiv (fun _ => D.cellIso.map_rel_iff)).trans_le
    (cap (D.cellIso x))

theorem physical_cells {n : ℕ} (pos : 3≤n) (o : Odd n) : partitioned n ↔ allowed n := by
  constructor
  · rintro ⟨W,fin,size,G,nut,vo,ed,h⟩
    have z : partitionedCap n (Fintype.card W) := ⟨W,fin,size,G,nut,vo,ed,h,fun _ => count.le _⟩
    exact (classification n pos o).mp (((cells_cap (by omega) o).mp z).cells)
  intro a
  obtain ⟨W,fin,size,G,nut,vo,ed,h,_⟩ := marked_partition o (marked_positive o pos a)
  exact ⟨W,fin,size,G,nut,vo,ed,h⟩

theorem cell26 {n : ℕ} (pos : 3≤n) (o : Odd n) (a : allowed n) :
    partitionedCap n 26 := marked_partition o (marked_positive o pos a)

theorem physical_minimum {p d : ℕ} (pr : p.Prime) (big : 17<p) :
    partitionedCap p d ↔ fit p d :=
  (cells_cap pr.pos (pr.odd_of_ne_two (by omega))).trans (marked_exact pr big)

theorem example167 : ¬partitioned 167 :=
  fun h => check167 ((classification 167 (by decide) (by decide)).mpr
    ((physical_cells (by decide) (by decide)).mp h))

theorem minimum_examples :
    (partitionedCap 43 18 ∧ ¬partitionedCap 43 17) ∧
    (partitionedCap 239 24 ∧ ¬partitionedCap 239 23) ∧
    (partitionedCap 443 26 ∧ ¬partitionedCap 443 25) := by
  simp only [physical_minimum (show Nat.Prime 43 by decide +kernel) (by decide),
    physical_minimum (show Nat.Prime 239 by decide +kernel) (by decide),
    physical_minimum (show Nat.Prime 443 by decide +kernel) (by decide)]
  unfold fit
  decide

theorem physical_sharp (B d : ℕ) (t : d=18 ∨ d=20 ∨ d=24 ∨ d=26) :
    ∃ p>B, p.Prime ∧ Odd p ∧ partitionedCap p d ∧ ¬boundedOrder (17*p) (d-1) := by
  obtain ⟨p,g,pr,o,m,w⟩ := each_minimum B d t
  exact ⟨p,g,pr,o,marked_partition o m,w⟩

theorem exceptional_bound {p d : ℕ} (pr : p.Prime) (big : 17<p) (h : ¬allowed p)
    (ex : boundedOrder (17*p) d) : p≤2*(2*d+1)^17 := by
  by_contra! b
  exact h ((physical_cells (by omega) (pr.odd_of_ne_two (by omega))).mp (by
    have o := pr.odd_of_ne_two (by omega)
    let : Fact p.Prime := ⟨pr⟩
    obtain ⟨W,fin,size,G,nut,vo,ed,on,_⟩ :=
      marked_partition o (fit_marked o ((sharp_order pr big b).mp ex))
    exact ⟨W,fin,size,G,nut,vo,ed,on⟩))

end NutBlocks
end
end
