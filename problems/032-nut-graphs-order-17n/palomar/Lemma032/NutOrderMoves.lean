module

public import Lemma032.NutOrderRecovery

@[expose] public section

section
/-! The two by two quotient matrix of an odd nut with two vertex
orbits. The mixed degrees are strict because a complete mixed
relation would violate the determinant equation. -/
noncomputable section
open Nut19 NutBlocks NutDensity Finset Classical
namespace NutPrime
variable {W : Type} [Fintype W] {G : SimpleGraph W} (C : Colours G)

structure Ratios (i j : Fin 2) where
  ne : i≠j
  a : ℕ
  b : ℕ
  k : ℕ
  l : ℕ
  left : ∀ x : C.Part i, C.into i x.val=k
  across : ∀ x : C.Part i, C.into j x.val=a
  right : ∀ y : C.Part j, C.into j y.val=l
  back : ∀ y : C.Part j, C.into i y.val=b
  edges : Fintype.card (C.Part i)*a=Fintype.card (C.Part j)*b
  bal : k*l=a*b
  ap : 0<a
  bp : 0<b
  kp : 0<k
  lp : 0<l
  alt : a<Fintype.card (C.Part j)
  blt : b<Fintype.card (C.Part i)
  klt : k<Fintype.card (C.Part i)
  llt : l<Fintype.card (C.Part j)
  totalL : ∀ x : C.Part i, count (G.Adj x.val)=k+a
  totalR : ∀ y : C.Part j, count (G.Adj y.val)=l+b

theorem orbit_degree {i j : Fin 2} (ne : i≠j) (x : W) :
    count (G.Adj x) = C.into i x + C.into j x := by
  rw [Colours.into,Colours.into,count.sum,count.sum,count.sum,C.split i j ne]

theorem orbit_balance (o : Odd (Fintype.card W)) (nut : IsNut G)
    {i j : Fin 2} (ne : i≠j) (x : C.Part i) (y : C.Part j) :
    C.into i x.val*C.into j y.val = C.into j x.val*C.into i y.val := by
  obtain ⟨_,z,nz,span⟩ := nut
  have same {d : Fin 2} (u v : C.Part d) : z u.val=z v.val := by
    obtain ⟨g,h⟩ := C.move u v
    exact (fixed_profile o nz span g u.val).symm.trans (congrArg z h)
  have rel (v : W) :
      (C.into i v:ℝ)*z x.val+(C.into j v:ℝ)*z y.val=0 := by
    have h := (span z).mpr ⟨1,by simp⟩ v
    rw [C.split i j ne] at h
    simpa only [fun t => same t x,fun t => same t y,count.cast,Colours.into] using h
  have eq : (C.into i x.val:ℝ)*C.into j y.val=(C.into j x.val:ℝ)*C.into i y.val := by
    apply mul_right_cancel₀ (nz x.val)
    linear_combination (C.into j y.val:ℝ)*rel x.val - (C.into j x.val:ℝ)*rel y.val
  exact_mod_cast eq

theorem strict_mixed {m n a b k l : ℕ} (kl : k<m) (ll : l<n)
    (ab : a≤n) (e : m*a=n*b) (d : k*l=a*b) : a<n := by
  refine ab.lt_of_ne ?_
  intro an
  subst n
  rw [mul_comm m] at e
  have eq := Nat.eq_of_mul_eq_mul_left (by omega : 0<a) e
  have bound : k*l < m*a :=
    lt_of_le_of_lt (Nat.mul_le_mul_right l kl.le) (Nat.mul_lt_mul_of_pos_left ll (by omega))
  rw [d,eq,mul_comm b] at bound
  exact lt_irrefl _ bound

def ratios (o : Odd (Fintype.card W)) (nut : IsNut G)
    {i j : Fin 2} (ne : i≠j) : Ratios C i j := by
  let x := Classical.choice (C.full i)
  let y := Classical.choice (C.full j)
  have left (u : C.Part i) := part_edges C u x i
  have across (u : C.Part i) := part_edges C u x j
  have right (v : C.Part j) := part_edges C v y j
  have back (v : C.Part j) := part_edges C v y i
  have e : Fintype.card (C.Part i)*C.into j x.val=Fintype.card (C.Part j)*C.into i y.val :=
    count.constant (fun u : C.Part i => fun v : C.Part j => G.Adj u.val v.val)
      across (fun v => by
        refine Eq.trans ?_ (back v)
        apply count.relabel (Equiv.refl _)
        intro u
        exact G.adj_comm _ _)
  have d := orbit_balance C o nut ne x y
  have kl : C.into i x.val<Fintype.card (C.Part i) :=
    count.lt (P:=fun t : C.Part i => G.Adj x.val t.val) (x:=x) (G.loopless.irrefl _)
  have ll : C.into j y.val<Fintype.card (C.Part j) :=
    count.lt (P:=fun t : C.Part j => G.Adj y.val t.val) (x:=y) (G.loopless.irrefl _)
  refine ⟨ne,C.into j x.val,C.into i y.val,C.into i x.val,C.into j y.val,
    left,across,right,back,e,d,neighbours C o nut _ _,neighbours C o nut _ _,
    neighbours C o nut _ _,neighbours C o nut _ _,?_,?_,kl,ll,?_,?_⟩
  · exact strict_mixed kl ll (count.le (fun t : C.Part j => G.Adj x.val t.val)) e d
  · exact strict_mixed ll kl (count.le (fun t : C.Part i => G.Adj y.val t.val))
      e.symm ((mul_comm ..).trans (d.trans (mul_comm ..)))
  · intro u
    rw [orbit_degree C ne,left u,across u]
  intro v
  rw [orbit_degree C ne.symm,right v,back v]

end NutPrime
end
end

section
/-! Only two displacements in an internal relation force both loads to divide two. -/
noncomputable section
open NutInc Nut19 NutBlocks NutDensity Finset Classical
namespace NutBlocks.Board
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] {D : Board I A B}

omit [Fintype A] [Fintype B] in
theorem tiny_dvd {k : ℕ} (pat : D.Pattern) (pos : 0<k) (load : D.Load k)
    (lt : ∀ x a, D.within x a ≤ 2) : k∣2 := by
  obtain ⟨x,y,e⟩ := pat.left.1
  have w := lt x y.2
  have s : D.shadow x.2 y.2 := ⟨x.1,y.1,e⟩
  rw [load,ite_eq_left_iff.mpr (fun ns => (ns s).elim)] at w
  interval_cases k <;> decide

theorem tinyBound [Nonempty I] [Nonempty A] [Nonempty B] {p : ℕ} [Fact p.Prime]
    (h : D.Pattern) (nut : IsNut D.graph) (odd : Odd (Fintype.card (V I A B)))
    (hi : Fintype.card I = p) (ma : Fintype.card A < p) (mb : Fintype.card B < p)
    (lt : ∀ x a, D.within x a ≤ 2) (rt : ∀ y b, D.rev.within y b ≤ 2)
    (cop : Nat.Coprime (Fintype.card A) (Fintype.card B)) :
    ∃ r s, Shape D.shadow r ∧ faithful D.shadow ∧ Shape D.rev.shadow s ∧
      faithful D.rev.shadow ∧ Fintype.card A*Fintype.card B ∣ r*s*44 := by
  have pp : p.Prime := Fact.out
  have ca := pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt Fintype.card_pos ma)
  have cb := pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt Fintype.card_pos mb)
  obtain ⟨c,u⟩ := h.uniform (by rw [Fintype.card_prod,hi]; exact cb.mul_left cop)
  obtain ⟨d,v⟩ := h.rev.uniform (by rw [Fintype.card_prod,hi]; exact ca.mul_left cop.symm)
  obtain rfl : c=d := u.eq v
  obtain ⟨pos,small⟩ := proper h nut odd u v
  rw [hi] at small
  obtain ⟨N⟩ := numbering h hi ma mb pos small u v
  obtain ⟨a,pa,_,la⟩ := N.load h pos small u
  obtain ⟨b,pb,_,lb⟩ := N.rev.load h.rev pos small v
  obtain ⟨r,sr⟩ := h.shape
  obtain ⟨s,ss⟩ := h.rev.shape
  refine ⟨r,s,sr,nonsingular la v sr nut,ss,nonsingular lb u ss (revNut nut),?_⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty (I × A))
  obtain ⟨y⟩ := (inferInstance : Nonempty (I × B))
  have e := balance h nut odd u v x y
  rw [la.total sr x,show count (D.R y) = s*b from lb.total ss y,mul_mul_mul_comm] at e
  apply dvd_trans (dvd_mul_right _ (c*c))
  rw [← e]
  exact mul_dvd_mul_left _ ((mul_dvd_mul (tiny_dvd h pa la lt)
    (tiny_dvd h.rev pb lb rt)).trans (by decide : 2*2∣44))

end NutBlocks.Board

namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

theorem height (i) (x : D.Row i) : D.f (D.place i x)=x.1 := by
  rw [place,D.raise,x.2.property.2,zero_add]

theorem tiny [Fact p.Prime] (b : D.binary) (i : Fin 2) (x : D.Row i) (y : D.Level i 0) :
    count (fun z => G.Adj (D.place i x) (D.place i (z,y))) ≤ 2 := by
  unfold count
  by_cases ex : ∃ z, G.Adj (D.place i x) (D.place i (z,y))
  · obtain ⟨z,e⟩ := ex
    apply le_trans (b:=(Finset.card {z,x.1+x.1-z}))
    · apply card_le_card
      intro w h
      have j := (mem_filter.mp h).2
      obtain ⟨g,r⟩ := D.at_x ⟨(D.place_colour i x).trans (D.place_colour i (z,y)).symm,e⟩
        ⟨(D.place_colour i x).trans (D.place_colour i (w,y)).symm,j⟩
      obtain ⟨u,_,s⟩ := D.slopes g
      have eq := s (D.place i x) (D.place i (z,y))
      simp only [mem_insert,mem_singleton]
      rcases r with ⟨a,c⟩ | ⟨a,c⟩ <;> rw [a,c,D.height,D.height,D.height] at eq <;>
        change _ = u*(z-x.1) at eq
      · change w-x.1 = _ at eq
        rcases b g u s with rfl|rfl
        · exact .inl (by linear_combination eq)
        exact .inr (by linear_combination eq)
      change x.1-w = _ at eq
      rcases b g u s with rfl|rfl
      · exact .inr (by linear_combination -eq)
      exact .inl (by linear_combination -eq)
    exact (card_insert_le _ _).trans (by simp)
  push Not at ex
  simp [ex]

theorem not_binary (o : Odd (Fintype.card W)) : ¬D.binary := by
  intro b
  let : Fact p.Prime := ⟨D.prime⟩
  let : D.Slim := ⟨.inr b⟩
  have l := D.large
  have : Nonempty (D.Level 0 0) := Fintype.card_pos_iff.mp (by rw [D.cards];exact D.law.positive _)
  have : Nonempty (D.Level 1 0) := Fintype.card_pos_iff.mp (by rw [D.cards];exact D.law.positive _)
  have h := D.cellPattern o D.realization
  obtain ⟨r,s,a,u,c,v,e⟩ := Board.tinyBound h (Transport.nut D.cellIso D.nut)
    (by rw [Fintype.card_congr D.cellIso.toEquiv];exact o)
    (ZMod.card p) (by rw [D.cards];have := D.small 0;omega)
    (by rw [D.cards];have := D.small 1;omega)
    (D.tiny b 0) (D.tiny b 1) (by rw [D.cards,D.cards];exact D.cop)
  exact no_pair Fintype.card_pos Fintype.card_pos
    (by rw [D.cards,D.cards];exact D.size) (a.admissible_degree u) (c.admissible_degree v) e

end NutPrime.Deck
end
end

section
/-! Count the kernel and image on affine levels. -/
noncomputable section
open Nut19 NutBlocks NutDensity Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

variable [Fact p.Prime]

theorem unique_slope {g : GroupOf G} {a b : ZMod p} (h : D.slope g a)
    (e : D.slope g b) : a=b := by
  obtain ⟨x⟩ := D.C.full 0
  have r := (h x.val ((D.T 1).val x.val)).symm.trans (e x.val _)
  simpa only [D.raise,add_sub_cancel_left,mul_one] using r

def scale (g : GroupOf G) : (ZMod p)ˣ :=
  Units.mk0 (D.slopes g).choose (D.slopes g).choose_spec.1

theorem scale_law (g : GroupOf G) : D.slope g (D.scale g).val :=
  (D.slopes g).choose_spec.2

def dilation : GroupOf G →* (ZMod p)ˣ where
  toFun := D.scale
  map_one' := Units.ext (D.unique_slope (D.scale_law 1) (by intro x y; rw [Units.val_one,one_mul];rfl))
  map_mul' g h := Units.ext (D.unique_slope (D.scale_law _) (D.combine (D.scale_law g) (D.scale_law h)))

def spanSize := Fintype.card (D.dilation.range)

theorem span_spec (o : Odd (Fintype.card W)) : 2<D.spanSize ∧ D.spanSize∣p-1 := by
  constructor
  · by_contra! l
    have v : D.spanSize ∣ 2 := by
      have h : 0<D.spanSize := Fintype.card_pos
      have b : D.spanSize=1 ∨ D.spanSize=2 := by omega
      rcases b with b|b <;> rw [b]
      decide
    apply D.not_binary o
    intro g u h
    let y : D.dilation.range := ⟨D.dilation g,g,rfl⟩
    have t : y^2=1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_card (x:=y)).trans v)
    rw [D.unique_slope h (D.scale_law g)]
    exact sq_eq_one_iff.mp (congrArg (fun z : D.dilation.range => z.val.val) t)
  have e := D.dilation.range.card_subgroup_dvd_card
  rwa [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card] at e

theorem kernel_size : Fintype.card D.dilation.ker = p*Fintype.card D.K := by
  let send (b : ZMod p × D.K) := D.T b.1*b.2.val
  have sends (b : ZMod p × D.K) (x) : D.f ((send b).val x)=D.f x+b.1 := by
    change D.f ((D.T b.1).val (b.2.val.val x))=_
    rw [D.raise,show D.f (b.2.val.val x)=D.f x from b.2.property x]
  have okay (b : ZMod p × D.K) : send b ∈ D.dilation.ker := by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    apply D.unique_slope (D.scale_law (send b))
    intro x y
    rw [sends,sends,Units.val_one,one_mul,add_sub_add_right_eq_sub]
  let t : ZMod p × D.K → D.dilation.ker := fun b => ⟨send b,okay b⟩
  have bij : Function.Bijective t := by
    obtain ⟨x⟩ := D.C.full 0
    constructor
    · rintro ⟨a,g⟩ ⟨b,h⟩ r
      have e : send (a,g)=send (b,h) := congrArg Subtype.val r
      have w := congrArg (fun v : GroupOf G => D.f (v.val x.val)) e
      simp only [sends,add_right_inj] at w
      subst b
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
    intro g
    have one : (D.scale g.val).val=1 := congrArg Units.val (MonoidHom.mem_ker.mp g.property)
    let a := D.f (g.val.val x.val) - D.f x.val
    let k := (D.T a)⁻¹ * g.val
    have r : D.T a*k=g.val := mul_inv_cancel_left _ _
    have m : k ∈ D.K := by
      intro v
      have s := D.scale_law g.val x.val v
      have w := D.raise a (k.val v)
      change D.f ((D.T a*k).val v)=D.f (k.val v)+a at w
      rw [r] at w
      rw [one,one_mul] at s
      dsimp only [a] at w
      change D.f (k.val v)=D.f v
      linear_combination s-w
    exact ⟨(a,⟨k,m⟩),Subtype.ext r⟩
  rw [← Fintype.card_congr (Equiv.ofBijective t bij),Fintype.card_prod,ZMod.card]

theorem group_size : Fintype.card (GroupOf G)=D.spanSize*(p*Fintype.card D.K) := by
  have h := D.dilation.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange D.dilation).toEquiv,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,D.kernel_size] at h
  exact h

end NutPrime.Deck
end
end

section
/-! An undirected edge orbit consists of one or two orbits on ordered pairs. -/
noncomputable section
open Nut19 NutBlocks NutDensity Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

open MulAction

def inside (i : Fin 2) (t : W × W) :=
  D.C.c t.1=i ∧ D.C.c t.2=i ∧ G.Adj t.1 t.2

theorem inside_total {i : Fin 2} {k : ℕ}
    (deg : ∀ v : D.C.Part i, D.C.into i v.val=k) : count (D.inside i)=D.m i*p*k := by
  let R (t : D.C.Part i × D.C.Part i) := G.Adj t.1.val t.2.val
  let e : {t // D.inside i t} ≃ {t // R t} :=
    ⟨fun t => ⟨(⟨t.val.1,t.property.1⟩,⟨t.val.2,t.property.2.1⟩),t.property.2.2⟩,
      fun t => ⟨(t.val.1.val,t.val.2.val),t.val.1.property,t.val.2.property,t.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_subtype,← Levels.count_filter,← Levels.count_filter] at h
  rw [h,count.sum,Fintype.sum_prod_type]
  have line (v : D.C.Part i) : (∑ w : D.C.Part i, if R (v,w) then 1 else 0)=k :=
    (count.sum _).symm.trans (deg v)
  simp only [line,sum_const,card_univ,smul_eq_mul,D.law.size]

theorem arc_count {i : Fin 2} {k : ℕ}
    (deg : ∀ v : D.C.Part i, D.C.into i v.val=k)
    {x y : W} (a : D.C.c x=i) (b : D.C.c y=i) (e : G.Adj x y) :
    ∃ r : ℕ, r≤2 ∧ D.m i*p*k=r*Fintype.card (orbit (GroupOf G) (x,y)) := by
  let A (x y : W) := univ.filter (fun z => z∈orbit (GroupOf G) (x,y))
  have card (x y) : Fintype.card (orbit (GroupOf G) (x,y))=(A x y).card := by
    rw [Fintype.card_subtype]
  have incl {u v} (h : D.C.c u=i) (l : D.C.c v=i) (s : G.Adj u v)
      (z) (t : z ∈ A u v) : D.inside i z := by
    obtain ⟨g,rfl⟩ := mem_orbit_iff.mp (mem_filter.mp t).2
    exact ⟨(D.colour g u).trans h,(D.colour g v).trans l,(g.property u v).mpr s⟩
  have eq : univ.filter (D.inside i)=A x y ∪ A y x := by
    ext z
    rw [mem_filter,mem_union]
    constructor
    · rintro ⟨_,u,v,q⟩
      obtain ⟨g,r⟩ := D.three e q (a.trans u.symm) (b.trans v.symm)
      rcases r with ⟨j,l⟩|⟨j,l⟩
      · exact .inl (mem_filter.mpr ⟨mem_univ _,mem_orbit_iff.mpr ⟨elem g,Prod.ext j l⟩⟩)
      exact .inr (mem_filter.mpr ⟨mem_univ _,mem_orbit_iff.mpr ⟨elem g,Prod.ext l j⟩⟩)
    exact fun t => ⟨mem_univ _,t.elim (incl a b e z) (incl b a e.symm z)⟩
  rw [← D.inside_total deg,count,eq,card]
  by_cases t : orbit (GroupOf G) (x,y) = orbit (GroupOf G) (y,x)
  · have same : A x y=A y x := by unfold A; rw [t]
    exact ⟨1,by decide,by rw [← same,union_idempotent,one_mul]⟩
  have disj : Disjoint (A x y) (A y x) := by
    rw [Finset.disjoint_left]
    intro z h l
    exact t ((orbit_eq_iff.mpr (mem_filter.mp h).2).symm.trans
      (orbit_eq_iff.mpr (mem_filter.mp l).2))
  have same : (A x y).card=(A y x).card := by
    apply card_equiv (Equiv.prodComm W W)
    intro z
    simp only [A,mem_filter,mem_univ,true_and,mem_orbit_iff]
    exact ⟨fun ⟨g,h⟩ => ⟨g,congrArg Prod.swap h⟩,fun ⟨g,h⟩ => ⟨g,congrArg Prod.swap h⟩⟩
  exact ⟨2,by decide,by rw [card_union_of_disjoint disj,←same,two_mul]⟩

end NutPrime.Deck
end
end

section
/-! An ordered pair on distinct levels has stabilizer in the kernel.
Count its kernel orbit first, then its full orbit. -/
noncomputable section
open Nut19 NutBlocks NutDensity Finset Classical
namespace NutPrime.Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

open MulAction

theorem block_orbit (x : W) :
    Fintype.card (D.Block x) = Fintype.card (orbit D.K x) := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl W) fun y => by
    rw [mem_orbit_iff]
    exact ⟨fun ⟨k,m,e⟩ => ⟨⟨k,m⟩,e⟩,fun ⟨k,e⟩ => ⟨k.val,k.property,e⟩⟩

theorem arc_block {x y : W} (c : D.C.c x=D.C.c y) :
    Fintype.card (D.Block x) ∣ Fintype.card (orbit D.K (x,y)) ∧
    Fintype.card (orbit D.K (x,y)) ≤ Fintype.card (D.Block x)*Fintype.card (D.Block x) := by
  rw [D.block_orbit]
  constructor
  · have sub : stabilizer D.K (x,y) ≤ stabilizer D.K x :=
      fun _ h => mem_stabilizer_iff.mpr (congrArg Prod.fst (mem_stabilizer_iff.mp h))
    have dv := Subgroup.card_dvd_of_le sub
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at dv
    obtain ⟨q,hq⟩ := dv
    refine ⟨q,?_⟩
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α:=stabilizer D.K (x,y)))
    rw [card_orbit_mul_card_stabilizer_eq_card_group,mul_assoc,mul_comm q,←hq,
      card_orbit_mul_card_stabilizer_eq_card_group]
  have f : ∀ z : orbit D.K (x,y), z.val.1 ∈ orbit D.K x ∧ z.val.2 ∈ orbit D.K y := by
    rintro ⟨z,h⟩
    obtain ⟨g,rfl⟩ := mem_orbit_iff.mp h
    exact ⟨mem_orbit_iff.mpr ⟨g,rfl⟩,mem_orbit_iff.mpr ⟨g,rfl⟩⟩
  let e : orbit D.K (x,y) → (orbit D.K x × orbit D.K y) :=
    fun z => (⟨z.val.1,(f z).1⟩,⟨z.val.2,(f z).2⟩)
  have h := Fintype.card_le_of_injective e (fun _ _ t => Subtype.ext
    (Prod.ext (congrArg (fun z => z.1.val) t) (congrArg (fun z => z.2.val) t)))
  rw [Fintype.card_prod,←D.block_orbit,←D.block_orbit,←D.constant c,D.block_orbit] at h
  exact h

variable [Fact p.Prime]

theorem pair_stab {x y : W} (n : D.f x ≠ D.f y) :
    stabilizer (GroupOf G) (x,y) ≤ D.K := by
  intro g h
  have a : g.val x=x := congrArg Prod.fst (mem_stabilizer_iff.mp h)
  have b : g.val y=y := congrArg Prod.snd (mem_stabilizer_iff.mp h)
  obtain ⟨u,_,l⟩ := D.slopes g
  have w := l y x
  rw [a,b] at w
  have s : u=1 := mul_right_cancel₀ (sub_ne_zero.mpr n) (w.symm.trans (one_mul _).symm)
  intro t
  have r := l x t
  rw [a,s,one_mul] at r
  exact sub_left_inj.mp r

theorem pair_index {x y : W} (n : D.f x ≠ D.f y) :
    Fintype.card (orbit (GroupOf G) (x,y)) =
    D.spanSize*(p*Fintype.card (orbit D.K (x,y))) := by
  have e := Fintype.card_congr (Subgroup.subgroupOfEquivOfLe (D.pair_stab n)).toEquiv
  rw [stabilizer_subgroupOf] at e
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α:=stabilizer (GroupOf G) (x,y)))
  rw [card_orbit_mul_card_stabilizer_eq_card_group,D.group_size,←e,mul_assoc,mul_assoc,
    card_orbit_mul_card_stabilizer_eq_card_group]

theorem moving {i : Fin 2} {k : ℕ}
    (deg : ∀ v : D.C.Part i, D.C.into i v.val=k)
    {x y : W} (a : D.C.c x=i) (b : D.C.c y=i) (e : G.Adj x y)
    (n : D.f x ≠ D.f y) :
    ∃ u : ℕ, 0<u ∧ u∣D.m i ∧ D.spanSize*u∣D.m i*k ∧ D.m i*k≤2*u*u*D.spanSize := by
  have u : Nonempty (D.Block x) := ⟨x,D.self x⟩
  have h := D.divides x
  rw [a] at h
  obtain ⟨r,l,t⟩ := D.arc_count deg a b e
  rw [D.pair_index n] at t
  obtain ⟨dv,bnd⟩ := D.arc_block (a.trans b.symm)
  refine ⟨_,Fintype.card_pos,h,?_⟩
  have eq : D.m i*k=r*(D.spanSize*Fintype.card (orbit D.K (x,y))) := by
    apply Nat.eq_of_mul_eq_mul_right D.prime.pos
    linear_combination t
  rw [eq]
  exact ⟨dvd_mul_of_dvd_right (mul_dvd_mul_left _ dv) _,
    (Nat.mul_le_mul l (Nat.mul_le_mul_left D.spanSize bnd)).trans_eq (by ring)⟩

end NutPrime.Deck
end
end

section
/-! The stationary alternative is an edge-transitive graph on just one level. -/
noncomputable section
open Nut19 NutBlocks NutDensity NutInc Finset Classical
namespace NutPrime

def possible (s m k : ℕ) :=
  (k<m ∧ (m=11 → k∣10)) ∨
  ∃ u : ℕ, 0<u ∧ u∣m ∧ s*u∣m*k ∧ m*k≤2*u*u*s

namespace Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p : ℕ} (D : Deck G p)

theorem even_side {i : Fin 2} {k : ℕ}
    (deg : ∀ v : D.C.Part i, D.C.into i v.val=k) : Even (D.m i*k) := by
  rcases Nat.even_or_odd (D.m i) with h|h
  · exact h.mul_right _
  have o : Odd (Fintype.card (D.C.Part i)) := by
    rw [D.law.size]
    exact h.mul (D.prime.odd_of_ne_two (by have := D.large;omega))
  let R : SimpleGraph (D.C.Part i) :=
    ⟨fun x y => G.Adj x.val y.val,⟨fun _ _ e => e.symm⟩,⟨fun _ => G.loopless.irrefl _⟩⟩
  exact (degree_even (G:=R) o deg).mul_left _

def fixedLevel (i : Fin 2) : Rel (D.Level i 0) := fun x y => G.Adj x.val y.val

theorem at_level {i : Fin 2} {x y : D.Level i 0} {g : GroupOf G}
    (h : g.val x.val=y.val) :
    ∃ a, preserves (D.fixedLevel i) a ∧ ∀ z : D.Level i 0, (a z).val=g.val z.val := by
  let : Fact p.Prime := ⟨D.prime⟩
  obtain ⟨u,b,n,t⟩ := D.affine g
  have s := t x.val
  rw [h,y.property.2,x.property.2,mul_zero,zero_add] at s
  subst b
  let a : Equiv.Perm (D.Level i 0) := g.val.subtypeEquiv (by
    intro v
    change (D.C.c v=i ∧ D.f v=0) ↔ (D.C.c (g.val v)=i ∧ D.f (g.val v)=0)
    simp only [D.colour,t,add_zero,mul_eq_zero,n,false_or])
  exact ⟨a,fun _ _ => g.property _ _,fun _ => rfl⟩

theorem static_shape {i : Fin 2} {k : ℕ} (pos : 0<k)
    (deg : ∀ v : D.C.Part i, D.C.into i v.val=k)
    (same : ∀ x y, D.C.c x=i → D.C.c y=i → G.Adj x y → D.f x=D.f y) :
    Shape (D.fixedLevel i) k := by
  refine ⟨fun _ _ h => h.symm,?_,?_,?_,pos⟩
  · intro x y
    obtain ⟨g,h⟩ := D.move (x.property.1.trans y.property.1.symm)
    obtain ⟨a,b,c⟩ := D.at_level (x:=x) (y:=y) h
    exact ⟨a,b,Subtype.ext ((c _).trans h)⟩
  · intro x y v w a b
    obtain ⟨g,h⟩ := D.three a b (x.property.1.trans v.property.1.symm)
        (y.property.1.trans w.property.1.symm)
    rcases h with ⟨l,r⟩|⟨l,r⟩
    · obtain ⟨t,q,f⟩ := D.at_level (x:=x) (y:=v) (g:=elem g) l
      exact ⟨t,q,.inl ⟨Subtype.ext ((f _).trans l),Subtype.ext ((f _).trans r)⟩⟩
    obtain ⟨t,q,f⟩ := D.at_level (x:=x) (y:=w) (g:=elem g) l
    exact ⟨t,q,.inr ⟨Subtype.ext ((f _).trans l),Subtype.ext ((f _).trans r)⟩⟩
  intro x
  let v : D.C.Part i := ⟨x.val,x.property.1⟩
  let e : {y // D.fixedLevel i x y} ≃ {z : D.C.Part i // G.Adj v.val z.val} :=
    ⟨fun y => ⟨⟨y.val.val,y.val.property.1⟩,y.property⟩,
      fun z => ⟨⟨z.val.val,z.val.property,
        (same x.val z.val.val x.property.1 z.val.property z.property).symm.trans x.property.2⟩,
        z.property⟩,fun _ => rfl,fun _ => rfl⟩
  have r := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_subtype,←Levels.count_filter,←Levels.count_filter] at r
  exact r.trans (deg v)

theorem alternative [Fact p.Prime] {i : Fin 2} {k : ℕ}
    (pos : 0<k) (deg : ∀ v : D.C.Part i, D.C.into i v.val=k) :
    possible D.spanSize (D.m i) k := by
  by_cases h : ∀ x y, D.C.c x=i → D.C.c y=i → G.Adj x y → D.f x=D.f y
  · have s := D.static_shape pos deg h
    have a : Nonempty (D.Level i 0) := Fintype.card_pos_iff.mp (by
      rw [D.cards]; exact D.law.positive _)
    let x := Classical.choice a
    left
    constructor
    · rw [← D.cards i 0,← s.reg x]
      exact count.lt (P:=D.fixedLevel i x) (x:=x) (G.loopless.irrefl _)
    intro l
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact s.prime_degree (p:=11) ((D.cards i 0).trans l)
  push Not at h
  obtain ⟨x,y,a,b,e,n⟩ := h
  exact .inr (D.moving deg a b e n)
end Deck
end NutPrime
end
end

section
/-! Exhaust the small quotient parameters only. The slope order divides mk
on the side with internal valency at least the size of a level. -/
namespace NutPrime

def checkpoint (s m k : ℕ) : Bool :=
  decide (k<m ∧ (m=11 → k∣10)) ||
    (List.range (m+1)).any fun u =>
      decide (0<u ∧ u∣m ∧ s*u∣m*k ∧ m*k≤2*u*u*s)

def priced (s d : ℕ) : Prop :=
  (18 ≤ d ∧ 3 ∣ s) ∨ (20 ≤ d ∧ (4 ∣ s ∨ 5 ∣ s)) ∨
  (24 ≤ d ∧ 7 ∣ s) ∨ (26 ≤ d ∧ 13 ∣ s)

instance (s d : ℕ) : Decidable (priced s d) := by unfold priced;infer_instance

def scan (m k : ℕ) : Bool :=
  let t := 17-m
  let l := m*t/k
  !decide (k*l=m*t ∧ 2∣m*k ∧ 2∣t*l) ||
    (List.range (m*k+1)).all fun s =>
      !decide (2<s ∧ s∣m*k) || !(checkpoint s m k) ||
      !(checkpoint s t l) || decide (priced s (k+t))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem scanned : (List.range 16).all
    (fun i => (List.range 9).all (fun j => scan (i+1) (i+1+j))) = true := by
  decide +kernel

variable {s m t k l d : ℕ}

theorem checkpoint_ok (a : 0<m) (h : possible s m k) : checkpoint s m k = true := by
  rw [checkpoint,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
  rcases h with h|⟨u,c,r,g,b⟩
  · exact .inl h
  exact .inr ⟨u,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd a r)),
    decide_eq_true ⟨c,r,g,b⟩⟩

theorem tariff (a : 0<m) (b : 0<t) (sum : m+t=17)
    (big : m≤k) (lim : k+t≤25) (prod : k*l=m*t) (e : Even (m*k)) (f : Even (t*l))
    (n : 2<s) (u : possible s m k) (v : possible s t l) : priced s (k+t) := by
  have div : s∣m*k := by
    rcases u with h|⟨w,_,_,r,_⟩
    · exact (big.not_gt h.1).elim
    exact (dvd_mul_right s w).trans r
  have le := Nat.le_of_dvd (show 0<m*k from Nat.mul_pos a (by omega)) div
  have x := List.all_eq_true.mp scanned (m-1) (List.mem_range.mpr (by omega))
  have y := List.all_eq_true.mp x (k-m) (List.mem_range.mpr (by omega))
  have eq : m*t/k=l := by rw [← prod,Nat.mul_div_cancel_left _ (by omega : 0<k)]
  rw [show m-1+1=m by omega,show m+(k-m)=k by omega,scan,show 17-m=t by omega,eq] at y
  have z : k*l=m*t ∧ 2∣m*k ∧ 2∣t*l := ⟨prod,even_iff_two_dvd.mp e,even_iff_two_dvd.mp f⟩
  simp only [decide_eq_true z,Bool.not_true,Bool.false_or] at y
  have q := List.all_eq_true.mp y s (List.mem_range.mpr (by omega))
  simpa only [n,div,true_and,decide_true,checkpoint_ok a u,checkpoint_ok b v,
    Bool.not_true,Bool.false_or,decide_eq_true_eq] using q

end NutPrime
end

section
/-! The mixed degrees have common multiplier one below 34. -/
noncomputable section
open Nut19 NutBlocks NutDensity Finset Classical
namespace NutPrime

theorem mixed_one {m t k l a b : ℕ} (pt : 0<t) (pa : 0<a)
    (sum : m+t=17) (cop : Nat.Coprime m t) (edges : m*a=t*b) (prod : k*l=a*b)
    (left : k+a<34) (right : l+b<34) : a=t ∧ b=m := by
  have dv : t∣a := cop.symm.dvd_of_dvd_mul_left ⟨b,edges⟩
  obtain ⟨z,rfl⟩ := dv
  have h : b=m*z := Nat.eq_of_mul_eq_mul_left pt (edges.symm.trans (by ring))
  subst b
  have c : z=1 := by
    by_contra ne
    have lz : 2≤z := by have := Nat.pos_of_mul_pos_left pa;omega
    have s : 34≤t*z+m*z := by
      rw [← add_mul,add_comm,sum]
      omega
    have a : k<m*z := by omega
    have b : l<t*z := by omega
    exact (Nat.mul_lt_mul_of_lt_of_lt a b).ne (prod.trans (mul_comm _ _))
  simp only [c,mul_one,and_self]

theorem priced.mono {s v x y : ℕ} (h : priced s x) (dv : s∣v) (e : x≤y) : priced v y := by
  rcases h with ⟨b,l⟩|⟨b,l|l⟩|⟨b,l⟩|⟨b,l⟩
  · exact .inl ⟨b.trans e,l.trans dv⟩
  · exact .inr (.inl ⟨b.trans e,.inl (l.trans dv)⟩)
  · exact .inr (.inl ⟨b.trans e,.inr (l.trans dv)⟩)
  · exact .inr (.inr (.inl ⟨b.trans e,l.trans dv⟩))
  exact .inr (.inr (.inr ⟨b.trans e,l.trans dv⟩))

namespace Deck
variable {W : Type} [Fintype W] {G : SimpleGraph W} {p d : ℕ} (D : Deck G p)

include D in
theorem small_bound (o : Odd (Fintype.card W)) (maxD : within G d) (lim : d≤25) :
    priced (p-1) d := by
  let : Fact p.Prime := ⟨D.prime⟩
  let r := ratios D.C o D.nut (i:=0) (j:=1) (by decide)
  obtain ⟨x⟩ := D.C.full 0
  obtain ⟨y⟩ := D.C.full 1
  have e : D.m 0*r.a=D.m 1*r.b := by
    have t := r.edges
    rw [D.law.size,D.law.size] at t
    apply Nat.eq_of_mul_eq_mul_right D.prime.pos
    linear_combination t
  have a := maxD x.val
  have b := maxD y.val
  rw [r.totalL x] at a
  rw [r.totalR y] at b
  have m := D.law.positive 0
  have t := D.law.positive 1
  obtain ⟨A,B⟩ := mixed_one t r.ap D.size D.cop e r.bal (by omega) (by omega)
  have w := r.bal
  rw [A,B,mul_comm (D.m 1)] at w
  rw [A] at a
  rw [B] at b
  obtain ⟨big,div⟩ := D.span_spec o
  have u := D.alternative r.kp r.left
  have v := D.alternative r.lp r.right
  have h := D.even_side r.left
  have j := D.even_side r.right
  rcases le_or_gt (D.m 0) r.k with c|c
  · exact (tariff m t D.size c (a.trans lim) w h j big u v).mono div a
  have g : D.m 1≤r.l := by
    by_contra! small
    exact (Nat.mul_lt_mul_of_lt_of_lt c small).ne w
  rw [mul_comm,mul_comm (D.m 0)] at w
  exact (tariff t m ((add_comm ..).trans D.size) g (b.trans lim) w j h big v u).mono div b
end Deck
end NutPrime
end
end
