module

public import Lemma032.NutOrderPrimeCells

@[expose] public section

section
noncomputable section
open Classical Finset NutInc
open scoped Sym2
namespace NutBlocks

variable {A : Type} [Fintype A] {R : Rel A} {r : ℕ}

/-- A central involution of a Sylow 2-subgroup pairs the vertices. -/
structure Pairing (R : Rel A) (t : Equiv.Perm A) : Prop where
  auto : preserves R t
  two : ∀ i, t (t i) = i
  free : ∀ i, t i ≠ i
  vert : ∀ i j, ∃ f : Equiv.Perm A, preserves R f ∧ (∀ x, f (t x) = t (f x)) ∧ f i = j
  edge : ∀ ⦃i j k l⦄, R i j → R k l → ∃ f : Equiv.Perm A, preserves R f ∧
    (∀ x, f (t x) = t (f x)) ∧ ((f i = k ∧ f j = l) ∨ (f i = l ∧ f j = k))

theorem Shape.pairing [Nonempty A] (s : Shape R r) (big : 1 < r)
    (m : dyadic (Fintype.card A)) (d : dyadic r) :
    ∃ t, Pairing R t := by
  let P : Sylow 2 (autos R) := Classical.arbitrary _
  have trans : ∀ i j, ∃ g : P, g.val.val i = j :=
    sylow_trans (autos R).subtype (fun i j => by
      obtain ⟨f,h,l⟩ := s.vert i j
      exact ⟨⟨f,h⟩,l⟩) m P
  obtain ⟨x⟩ := ‹Nonempty A›
  have many : 1 < Fintype.card A := by
    have t := count.le (R x)
    rw [s.reg] at t
    exact big.trans_le t
  have nt : Nontrivial P := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    have sur : Function.Surjective (fun g : P => g.val.val x) := trans x
    exact many.trans_le (Fintype.card_le_of_surjective _ sur)
  have cn := P.isPGroup.center_nontrivial
  have more := Fintype.one_lt_card_iff_nontrivial.mpr cn
  have dv := (P.isPGroup.to_subgroup (Subgroup.center P)).card_eq_or_dvd
  rw [Nat.card_eq_fintype_card] at dv
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card 2 (dv.resolve_left more.ne')
  let t : Equiv.Perm A := a.val.val.val
  have ht : ∀ i, t (t i) = i := by
    intro i
    have h := pow_orderOf_eq_one a
    rw [ha,pow_two] at h
    exact congrArg (fun z : Subgroup.center P => z.val.val.val i) h
  have c (g : P) (i : A) : g.val.val (t i) = t (g.val.val i) :=
    congrArg (fun z : P => z.val.val i) (Subgroup.mem_center_iff.mp a.property g)
  have fixed : ∀ i, t i ≠ i := by
    intro i fe
    have e : a = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro j
      obtain ⟨g,rfl⟩ := trans i j
      change t (g.val.val i) = g.val.val i
      rw [← c,fe]
    rw [e,orderOf_one] at ha
    contradiction
  refine ⟨t,a.val.val.property,ht,fixed,?_,?_⟩
  · intro i j
    obtain ⟨g,hg⟩ := trans i j
    exact ⟨_,g.val.property,c g,hg⟩
  · intro i j k l f g
    obtain ⟨q,hq⟩ := sylow_trans (s.edges big) (s.edgeMove big) (s.edgeCard big m d) P
      ⟨s(i,j),f⟩ ⟨s(k,l),g⟩
    have eq : s(q.val.val i,q.val.val j) = s(k,l) := congrArg Subtype.val hq
    exact ⟨_,q.val.property,c q,(Sym2.eq.trans Sym2.rel_iff).mp eq⟩

theorem Pairing.external {t : Equiv.Perm A} (p : Pairing R t)
    (s : Shape R r) (big : 1 < r) (i : A) : ¬R i (t i) := by
  intro adj
  have on (j : A) : R i j ↔ j = t i := by
    refine ⟨fun h => ?_,fun e => e.symm ▸ adj⟩
    obtain ⟨f,_,c,e⟩ := p.edge adj h
    rcases e with ⟨a,b⟩|⟨a,b⟩
    · exact b.symm.trans ((c i).trans (congrArg t a))
    · exact (show j = t (f (t i)) by rw [c,p.two,a]).trans (congrArg t b)
  have h := s.reg i
  rw [count.sum] at h
  simp [on] at h
  omega

end NutBlocks
end
end

section
noncomputable section
open Classical Finset NutInc
open scoped Sym2
namespace NutBlocks

variable {A : Type} {R : Rel A} {r : ℕ} {t : Equiv.Perm A}

theorem noTwins [Fintype A] (h : faithful R) {x y : A}
    (e : ∀ i, R i x ↔ R i y) : x = y := by
  by_contra ne
  let f (x i : A) : ℝ := if i=x then 1 else 0
  have v (i a : A) : row R (f a) i = if R i a then 1 else 0 := by
    rw [row,sum_eq_single a]
    · simp [f]
    · intro j _ g; simp [f,g]
    · simp
  have z := h (fun i => f x i - f y i)
    (fun i => by rw [subRow,v,v,e,sub_self]) x
  simp [f,ne] at z

namespace Pairing

def space (t : Equiv.Perm A) := Set.range (fun i => s(i,t i))
def cell (t : Equiv.Perm A) (x : A) : space t := ⟨s(x,t x),x,rfl⟩

theorem onto (t : Equiv.Perm A) : Function.Surjective (cell t) := by
  rintro ⟨_,i,rfl⟩; exact ⟨i,rfl⟩

def rep (i : space t) := (onto t i).choose

theorem cell_rep (i : space t) : cell t (rep i) = i := (onto t i).choose_spec

variable (p : Pairing R t)
include p

theorem same (x y : A) : cell t x = cell t y ↔ x = y ∨ x = t y := by
  rw [Subtype.ext_iff]
  change s(x,t x) = s(y,t y) ↔ _
  rw [Sym2.eq,Sym2.rel_iff]
  constructor
  · rintro (⟨e,_⟩|⟨e,_⟩)
    · exact Or.inl e
    · exact Or.inr e
  · rintro (rfl|rfl)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,p.two _⟩

theorem flip (i : A) : cell t (t i) = cell t i := (p.same _ _).mpr (Or.inr rfl)

theorem transport {f : Equiv.Perm A} (c : ∀ x, f (t x) = t (f x)) :
    ∃ g : Equiv.Perm (space t), ∀ i, g (cell t i) = cell t (f i) := by
  let q := fun a : space t => cell t (f (rep a))
  have act (i : A) : q (cell t i) = cell t (f i) := by
    unfold q
    rcases (p.same _ _).mp (cell_rep (cell t i)) with e|e
    · rw [e]
    · rw [e,c,p.flip]
  have bij : Function.Bijective q := by
    constructor
    · intro a b
      obtain ⟨i,rfl⟩ := onto t a
      obtain ⟨j,rfl⟩ := onto t b
      rw [act,act,p.same,p.same,← c,f.injective.eq_iff,f.injective.eq_iff]
      exact id
    · intro a
      obtain ⟨j,rfl⟩ := onto t a
      exact ⟨cell t (f.symm j),by rw [act,f.apply_symm_apply]⟩
  exact ⟨Equiv.ofBijective _ bij,act⟩

omit p in
def quotient (R : Rel A) (t : Equiv.Perm A) : Rel (space t) :=
  fun a b => ∃ x y, cell t x = a ∧ cell t y = b ∧ R x y

theorem liftEdge {x : A} {b : space t} (e : quotient R t (cell t x) b) :
    ∃ y, cell t y = b ∧ R x y := by
  obtain ⟨i,j,hi,hj,a⟩ := e
  rcases (p.same _ _).mp hi with h|h
  · subst i; exact ⟨_,hj,a⟩
  · subst i
    exact ⟨t j,(p.flip j).trans hj,by simpa only [p.two] using (p.auto _ _).mpr a⟩

omit p in
theorem transportRel {f : Equiv.Perm A} (h : preserves R f)
    {g : Equiv.Perm (space t)} (e : ∀ i, g (cell t i) = cell t (f i)) :
    preserves (quotient R t) g := by
  intro i j
  constructor
  · rintro ⟨x,y,l,r,a⟩
    refine ⟨f.symm x,f.symm y,g.injective ?_,g.injective ?_,(h _ _).mp ?_⟩
    · rwa [e,f.apply_symm_apply]
    · rwa [e,f.apply_symm_apply]
    · simpa
  · rintro ⟨x,y,rfl,rfl,a⟩
    exact ⟨_,_,(e x).symm,(e y).symm,(h _ _).mpr a⟩

omit p in
instance finSpace [Fintype A] : Fintype (space t) :=
  Fintype.ofSurjective _ (onto t)

theorem size [Fintype A] : Fintype.card (space t)*2 = Fintype.card A := by
  have h (a : space t) : count (fun x => cell t x = a) = 2 := by
    obtain ⟨i,rfl⟩ := onto t a
    refine Eq.trans ?_ (card_pair (p.free i).symm)
    unfold count
    apply congrArg Finset.card
    ext x
    simp only [mem_filter,mem_univ,true_and,p.same,mem_insert,mem_singleton]
  have l (x : A) : count (fun a => cell t x = a) = 1 := by
    rw [count.sum,sum_eq_single (cell t x)]
    · exact ite_eq_left rfl
    · intro a _ ne; simp [ne.symm]
    · simp
  simpa using (count.constant (fun a x => cell t x = a) h l)

theorem single [Fintype A] (s : Shape R r) (h : faithful R) (x y : A)
    (a : R x y) : ¬R x (t y) := by
  intro b
  have both {i j : A} (e : R i j) : R i (t j) := by
    obtain ⟨f,hf,c,g⟩ := p.edge a e
    have u := (hf _ _).mpr b
    rw [c] at u
    rcases g with ⟨l,k⟩|⟨l,k⟩
    · rwa [l,k] at u
    · rw [l,k] at u
      exact s.sym (by simpa only [p.two] using (p.auto _ _).mpr u)
  exact p.free y (noTwins h (fun i => ⟨fun w => by simpa [p.two] using both w,
    fun w => both w⟩))

end Pairing
end NutBlocks
end
end

section
noncomputable section
open Classical Finset NutInc
namespace NutBlocks

namespace Pairing

variable {A : Type} [Fintype A] {R : Rel A} {r : ℕ} {t : Equiv.Perm A}
    (p : Pairing R t) (s : Shape R r) (h : faithful R)
include p s h

theorem liftRow (f : space t → ℝ) (x : A) :
    row R (fun y => f (cell t y)) x = row (quotient R t) f (cell t x) := by
  rw [row,row,← sum_filter,← sum_filter]
  apply sum_bij (fun y _ => cell t y)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,x,i,rfl,rfl,(mem_filter.mp hi).2⟩
  · intro i hi j hj eq
    rcases (p.same _ _).mp eq with e|e
    · exact e
    · exact (p.single s h x j (mem_filter.mp hj).2 (e ▸ (mem_filter.mp hi).2)).elim
  · intro y hy
    obtain ⟨j,e,w⟩ := p.liftEdge (mem_filter.mp hy).2
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,w⟩,e⟩
  · intro _ _; rfl

theorem descends : faithful (quotient R t) := by
  intro f kernel i
  obtain ⟨x,rfl⟩ := onto t i
  exact h (fun y => f (cell t y))
    (fun z => (p.liftRow s h f z).trans (kernel _)) x

theorem shape : Shape (quotient R t) r := by
  refine ⟨?_,?_,?_,?_,s.pos⟩
  · rintro _ _ ⟨i,j,rfl,rfl,a⟩
    exact ⟨j,i,rfl,rfl,s.sym a⟩
  · intro a b
    obtain ⟨x,rfl⟩ := onto t a
    obtain ⟨y,rfl⟩ := onto t b
    obtain ⟨f,hf,c,e⟩ := p.vert x y
    obtain ⟨g,hg⟩ := p.transport c
    exact ⟨g,transportRel hf hg,(hg x).trans (congrArg (cell t) e)⟩
  · rintro _ _ _ _ ⟨i,j,rfl,rfl,a⟩ ⟨k,l,rfl,rfl,b⟩
    obtain ⟨f,hf,c,e⟩ := p.edge a b
    obtain ⟨g,hg⟩ := p.transport c
    refine ⟨g,transportRel hf hg,?_⟩
    rw [hg,hg]
    rcases e with ⟨u,v⟩|⟨u,v⟩ <;> simp [u,v]
  · intro a
    obtain ⟨x,rfl⟩ := onto t a
    have e := p.liftRow s h (fun _ => 1) x
    simp only [row,count.cast,s.reg,mul_one] at e
    exact_mod_cast e.symm

end Pairing

/-- A vertex- and edge-transitive binary symmetric relation of 2-power
order and 2-power degree greater than one is singular over the reals. -/
theorem power_two {A : Type} [Fintype A] [Nonempty A] {R : Rel A} {r : ℕ}
    (s : Shape R r) (m : dyadic (Fintype.card A)) (d : dyadic r)
    (big : 1 < r) (h : faithful R) : False := by
  obtain ⟨t,q⟩ := s.pairing big m d
  obtain ⟨x⟩ := ‹Nonempty A›
  let : Nonempty (Pairing.space t) := ⟨Pairing.cell t x⟩
  have less : Fintype.card (Pairing.space t) < Fintype.card A := by
    have c := q.size
    have nz : 0 < Fintype.card A := Fintype.card_pos
    omega
  have dd : dyadic (Fintype.card (Pairing.space t)) := by
    have e : Fintype.card (Pairing.space t) ∣ 2^m.choose :=
      ⟨2,m.choose_spec.symm.trans q.size.symm⟩
    obtain ⟨a,_,z⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp e
    exact ⟨a,z⟩
  exact power_two (q.shape s h) dd d big (q.descends s h)
termination_by Fintype.card A
decreasing_by exact less

end NutBlocks
end
end

section
noncomputable section
open Classical Finset NutInc
namespace NutBlocks.Shape

variable {X : Type} [Fintype X] {R : Rel X} {r : ℕ}

def miss (R : Rel X) (i j : X) : Prop := i ≠ j ∧ ¬R i j

theorem avoid (s : Shape R r) (big : 1 < r) (x : X) :
    count (miss R x) + r + 1 = Fintype.card X := by
  have e : (∑ i, if i=x then 1 else 0 : ℕ) = 1 := by simp
  have n : count (miss R x) + count (R x) + (∑ i, if i=x then 1 else 0 : ℕ) =
      ∑ _ : X, (1 : ℕ) := by
    rw [count.sum,count.sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : i=x
    · subst i; simp [miss,s.noLoop big]
    · by_cases v : R x i <;> simp [miss,h,Ne.symm h,v]
  simpa only [s.reg,e,sum_const,card_univ,smul_eq_mul,mul_one] using n

theorem commonMiss (s : Shape R r) (h : faithful R) (big : 1 < r)
    (short : r+1 < Fintype.card X) {x y : X} (adj : R x y) :
    ∃ z, miss R x z ∧ miss R y z := by
  have nz : 0 < count (miss R x) := by have := s.avoid big x; omega
  obtain ⟨j,hj⟩ := card_pos.mp nz
  obtain ⟨xj,nxj⟩ := (mem_filter.mp hj).2
  have witness : ∃ k, ¬(R k x ↔ R k j) := by
    by_contra! eq
    exact xj (noTwins h eq)
  have send {a b t : X} (l : R a b) (u : miss R a t) (v : miss R b t) :
      ∃ z, miss R x z ∧ miss R y z := by
    obtain ⟨g,hg,e⟩ := s.edge l adj
    have pass (w : X) (z : miss R w t) : miss R (g w) (g t) :=
      ⟨g.injective.ne z.1,mt (hg _ _).mp z.2⟩
    rcases e with ⟨a',b'⟩|⟨a',b'⟩
    · exact ⟨g t,a' ▸ pass a u,b' ▸ pass b v⟩
    · exact ⟨g t,b' ▸ pass b v,a' ▸ pass a u⟩
  obtain ⟨k,w⟩ := witness
  by_cases a : R k x
  · have b : ¬R k j := fun b => w (iff_of_true a b)
    exact send a ⟨fun z => nxj (by rw [← z]; exact s.sym a),b⟩ ⟨xj,nxj⟩
  have b : R k j := by_contra fun b => w (iff_of_false a b)
  exact send (t:=x) b ⟨fun z => nxj (z ▸ b),a⟩ ⟨xj.symm,mt (fun l => s.sym l) nxj⟩

/-- Count the length-two walks from a fixed vertex in the complement.
There is one or more to each original neighbour as well as all backtracks. -/
theorem complement_bound [Nonempty X] (s : Shape R r) (h : faithful R) (big : 1 < r)
    (short : r+1 < Fintype.card X) :
    r + (Fintype.card X - r - 1) ≤ (Fintype.card X - r - 1)^2 := by
  let m := Fintype.card X - r - 1
  obtain ⟨x⟩ := ‹Nonempty X›
  have d (y : X) : count (miss R y) = m := by have := s.avoid big y; unfold m; omega
  let P := fun y z => miss R x z ∧ miss R y z
  have col (z : X) : count (fun y => P y z) = if miss R x z then m else 0 := by
    by_cases a : miss R x z
    · have e : (fun y => P y z) = miss R z := by
        funext y
        have f : R y z ↔ R z y := ⟨fun b => s.sym b,fun b => s.sym b⟩
        simp only [P,a,true_and]
        exact propext (and_congr ne_comm (not_congr f))
      rw [ite_eq_left a,e,d]
    · simp [P,a,count]
  have lower (y : X) : (if R x y then 1 else 0) + (if y=x then m else 0) ≤ count (P y) := by
    by_cases eq : y=x
    · subst y
      simp [P,s.noLoop big,d x]
    rw [ite_eq_right eq,add_zero]
    split
    · next e =>
      obtain ⟨z,w⟩ := s.commonMiss h big short e
      exact count.pos (P:=P y) (x:=z) w
    · exact Nat.zero_le _
  have total := sum_le_sum (s:=univ) (fun y _ => lower y)
  rw [sum_add_distrib,← count.sum (R x),sum_ite_eq',count.transpose P] at total
  simp only [s.reg,col,mem_univ,ite_true,← sum_filter,sum_const,smul_eq_mul] at total
  change r + m ≤ count (miss R x)*m at total
  rw [d x] at total
  exact (pow_two m).symm ▸ total

end NutBlocks.Shape
end
end

section
noncomputable section
open Finset Classical NutInc
namespace NutBlocks.Shape
open PrimeMotion

variable {X : Type} [Fintype X] [Nonempty X] {R : Rel X} {r : ℕ}

/-- Prime order. Unoriented transitivity suffices. -/
theorem prime_degree {p : ℕ} [Fact p.Prime] (s : Shape R r) (card : Fintype.card X = p) :
    r ∣ p-1 := by
  by_cases big : 1 < r
  swap
  · have := s.pos
    rw [show r = 1 by omega]
    exact one_dvd _
  obtain ⟨f,hf,e,h⟩ := prime_perm (autos R) card s.vert
  change preserves R f at hf
  let S := univ.filter (fun i => R (e 0) (e i))
  have circ (i j : ZMod p) : j-i ∈ S ↔ R (e i) (e j) := by
    let P (x : ZMod p) := R (e x) (e (j-i+x))
    have step (x : ZMod p) : P (x+1) ↔ P x := by
      simpa only [P,h,← add_assoc] using hf (e x) (e (j-i+x))
    simpa only [P,sub_add_cancel,add_zero,S,mem_filter,mem_univ,true_and] using
      (walk P step i).symm
  have len : S.card = r := by
    apply Eq.trans _ (s.reg (e 0))
    exact count.relabel (P:=fun i => R (e 0) (e i)) e (fun _ => Iff.rfl)
  have pos : 0 < S.card := len.symm ▸ s.pos
  have no : 0 ∉ S := fun g => s.noLoop big _ (mem_filter.mp g).2
  have lt : S.card < p := by
    apply lt_of_lt_of_eq _ ((card_univ (α:=ZMod p)).trans (ZMod.card _))
    exact card_lt_card ⟨filter_subset _ _,fun z => no (z (mem_univ _))⟩
  by_cases full : S.card = p-1
  · rw [← len,full]
  rw [← len]
  apply paired_size pos lt
  intro x hx y hy
  have mem (i : ZMod p) (hi : i ∈ S) : R (e 0) (e i) := (mem_filter.mp hi).2
  obtain ⟨g,hg,act⟩ := s.edge (mem x hx) (mem y hy)
  let σ := e.trans (g.trans e.symm)
  have fix (i j : ZMod p) : σ j - σ i ∈ S ↔ j-i ∈ S := by
    simp only [circ,σ,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact hg _ _
  have aff : linearMove σ := by
    by_contra bad
    have eq : S = univ.erase 0 := by
      ext i
      simp only [mem_erase,mem_univ,and_true]
      refine ⟨fun l z => no (z ▸ l),fun l => ?_⟩
      have t := oneColour (fun v => v ∈ S) bad (fun a b => propext (fix a b))
        l (show x ≠ 0 from fun e => no (e ▸ hx))
      exact t.symm ▸ hx
    apply full
    rw [eq,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  refine ⟨σ,σ,aff,aff,?_⟩
  rcases act with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨fix,by simp [σ,a,b]⟩
  · refine Or.inr ⟨fun i j => ?_,by simp [σ,a,b]⟩
    rw [fix,circ,circ]
    exact ⟨fun z => s.sym z,fun z => s.sym z⟩

end NutBlocks.Shape
end
end

section
open NutInc
namespace NutBlocks

def admissible (m r : ℕ) : Bool :=
  decide (0 < r ∧ (1 < r → r < m) ∧
    (1 < r → r+1 < m → r+(m-r-1) ≤ (m-r-1)^2) ∧
    (m = 11 → r ∣ 10) ∧ (m = 16 → r ≠ 4 ∧ r ≠ 8))

theorem Shape.admissible_degree {X : Type} [Fintype X] [Nonempty X]
    {R : Rel X} {r : ℕ} (s : Shape R r) (h : faithful R) :
    admissible (Fintype.card X) r = true := by
  rw [admissible,decide_eq_true_eq]
  refine ⟨s.pos,fun big => ?_,s.complement_bound h,fun ord => ?_,fun ord => ?_⟩
  · obtain ⟨x⟩ := ‹Nonempty X›
    rw [← s.reg x]
    exact count.lt (s.noLoop big x)
  · let : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact s.prime_degree ord
  · have f : dyadic (Fintype.card X) := ⟨4,ord⟩
    constructor
    · intro e
      exact power_two s f ⟨2,e⟩ (by omega) h
    · intro e
      exact power_two s f ⟨3,e⟩ (by omega) h

def test (m : ℕ) : Bool :=
  let t := 17 - m
  (List.range (m+1)).all fun r =>
    !admissible m r || (List.range (t+1)).all fun s =>
      !admissible t s || decide (¬ m*t ∣ r*s*44)

set_option maxHeartbeats 600000 in
theorem table : (List.range 8).all (fun i => test (i+1)) = true := by decide +kernel

theorem no_pair_aux {m t r s : ℕ} (a : 0 < m) (sum : m+t = 17) (small : m ≤ t)
    (ar : admissible m r = true) (bs : admissible t s = true) :
    ¬ m*t ∣ r*s*44 := by
  have br : r < m+1 := by
    have z := (of_decide_eq_true ar).2.1
    omega
  have cs : s < t+1 := by
    have z := (of_decide_eq_true bs).2.1
    omega
  have v := List.all_eq_true.mp table (m-1) (List.mem_range.mpr (by omega))
  rw [show m-1+1=m by omega,test,show 17-m=t by omega] at v
  have z := List.all_eq_true.mp v r (List.mem_range.mpr br)
  simp only [ar,Bool.not_true,Bool.false_or] at z
  have w := List.all_eq_true.mp z s (List.mem_range.mpr cs)
  simpa only [bs,Bool.not_true,Bool.false_or,decide_eq_true_eq] using w

theorem no_pair {m t r s : ℕ} (a : 0 < m) (b : 0 < t) (sum : m+t = 17)
    (ar : admissible m r = true) (bs : admissible t s = true) :
    ¬ m*t ∣ r*s*44 := by
  rcases le_total m t with e|e
  · exact no_pair_aux a sum e ar bs
  rw [mul_comm m t,mul_comm r s]
  exact no_pair_aux b (by omega) e bs ar

end NutBlocks
end

section
open NutInc
namespace NutBlocks

theorem bad_large {p : ℕ} (hn : 3 ≤ p) (odd : Odd p) (h : ¬allowed p) :
    p.Prime ∧ 17 < p := by
  unfold allowed at h
  push Not at h
  obtain ⟨prime,h3,d,g,j,k,l⟩ := h
  have := Nat.odd_iff.mp odd
  refine ⟨prime,?_⟩
  by_contra! e
  interval_cases p <;> contradiction

private def budget : ℕ := 2^4*3^2*5*7*13

private theorem budget_dvd {m t : ℕ} (a : 0 < m) (b : 0 < t) (sum : m+t=17) :
    m*t ∣ 11*budget := by
  have f : m ≤ 16 := by omega
  rw [show t=17-m by omega]
  interval_cases m <;> decide

private theorem factor {p : ℕ} (prime : p.Prime) (l : 17 < p)
    (odd : Odd p) (h : ¬allowed p) :
    ∃ w, p*(p-1) = 2*w ∧ Nat.Coprime budget (w^2) := by
  unfold allowed at h
  push Not at h
  obtain ⟨_,_,d,g,j,k,z⟩ := h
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
  have f := aux 13 (by decide) (by decide) (by omega)
  exact (((((a.pow_left 4).mul_left (b.pow_left 2)).mul_left c).mul_left e).mul_left f).pow_right 2

theorem small_divisor {m t p r s : ℕ} (a : 0 < m) (b : 0 < t) (sum : m+t=17)
    (prime : p.Prime) (l : 17 < p) (odd : Odd p) (h : ¬allowed p)
    (e : m*t ∣ r*s*(p*(p-1))^2) :
    m*t ∣ r*s*44 := by
  obtain ⟨w,eq,c⟩ := factor prime l odd h
  have x : m*t ∣ (r*s*44)*budget := by
    apply dvd_trans (budget_dvd a b sum)
    exact ⟨r*s*4,by ring⟩
  have y : m*t ∣ (r*s*44)*w^2 := by
    apply dvd_trans e
    exact ⟨11,by rw [eq]; ring⟩
  simpa only [Nat.gcd_mul_left,c.gcd_eq_one,mul_one] using Nat.dvd_gcd x y

/-- Necessary condition from the marked physical graph. -/
theorem necessary {n : ℕ} (hn : 3 ≤ n) (odd : Odd n) (ex : admits n) :
    allowed n := by
  by_contra h
  obtain ⟨prime,l⟩ := bad_large hn odd h
  let : Fact n.Prime := ⟨prime⟩
  obtain ⟨I,A,B,fI,fA,fB,hi,a,b,sum,D,pat,nut,_⟩ := ex
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let : Nonempty A := Fintype.card_pos_iff.mp a
  let : Nonempty B := Fintype.card_pos_iff.mp b
  have cop : Nat.Coprime (Fintype.card A) (Fintype.card B) := by
    rw [← Nat.coprime_add_self_left,sum]
    exact (show Nat.Prime 17 by decide).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt b (by omega))
  have o : Odd (Fintype.card (V I A B)) := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,← mul_add,hi,sum]
    exact odd.mul (by decide)
  obtain ⟨r,s,sr,fr,ss,fs,e⟩ := Board.primeBound pat nut o hi (by omega) (by omega) cop
  exact no_pair a b sum (sr.admissible_degree fr) (ss.admissible_degree fs)
    (small_divisor a b sum prime l odd h e)

end NutBlocks
end
