module

public import Lemma032.NutOrderOrientation
public import Lemma032.NutOrderThree
public import Lemma032.NutOrderMoves
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

section
noncomputable section
open Classical Finset
namespace NutInc

/- Elementary proof of nonsingularity for disjoint k-subsets (equivalently
   the square full-rank inclusion matrix at levels k and n-k). -/
variable {n k : ℕ}

abbrev Piece (n k : ℕ) := {p : Finset (Fin n) // p.card = k}

def separated : Rel (Piece n k) := fun p q => Disjoint p.val q.val

theorem sepRow (f : Piece n k → ℝ) (p : Piece n k) :
    row separated f p = ∑ q, if Disjoint p.val q.val then f q else 0 := by
  apply sum_congr rfl; intro q _
  by_cases a : Disjoint p.val q.val <;> simp [separated,a]

theorem partialSum (hn : 2*k ≤ n) (f : Piece n k → ℝ)
    (h : ∀ p, row separated f p = 0) (B : Finset (Fin n)) (hb : B.card ≤ k) :
    (∑ p : Piece n k, if Disjoint B p.val then f p else 0) = 0 := by
  by_cases eq : B.card=k
  · simpa only [sepRow] using h ⟨B,eq⟩
  have lt : B.card < k := by omega
  have z : ∑ i ∈ Bᶜ, ∑ p : Piece n k, (if Disjoint (insert i B) p.val then f p else 0) = 0 := by
    apply sum_eq_zero
    intro i m
    have e : i ∉ B := mem_compl.mp m
    apply partialSum hn f h (insert i B)
    rw [card_insert_of_notMem e]; omega
  rw [sum_comm] at z
  have t : 0 < n - (B.card+k) := by omega
  apply mul_left_cancel₀ (show ((n-(B.card+k):ℕ):ℝ) ≠ 0 by positivity)
  rw [mul_zero, mul_sum]
  refine Eq.trans (sum_congr rfl ?_) z
  intro p _
  by_cases d : Disjoint B p.val
  · have e : Bᶜ.filter (fun i => Disjoint (insert i B) p.val) = (B ∪ p.val)ᶜ := by
      ext i
      simp [disjoint_insert_left,d]
    rw [← sum_filter,e,sum_const,card_compl,card_union_of_disjoint d,p.property,
      Fintype.card_fin,nsmul_eq_mul,ite_eq_left d]
  · simp [disjoint_insert_left,d]
termination_by k - B.card
decreasing_by rw [card_insert_of_notMem e]; omega

theorem mixed (hn : 2*k ≤ n) (f : Piece n k → ℝ)
    (h : ∀ p, row separated f p = 0) (A B : Finset (Fin n)) (hb : A.card + B.card ≤ k) :
    (∑ p : Piece n k, if A ⊆ p.val ∧ Disjoint B p.val then f p else 0) = 0 := by
  induction A using Finset.induction_on generalizing B with
  | empty => simpa using partialSum hn f h B (by simpa using hb)
  | @insert a t ha ih =>
    rw [card_insert_of_notMem ha] at hb
    have v : (insert a B).card ≤ B.card+1 := card_insert_le _ _
    have z := sub_eq_zero.mpr ((ih B (by omega)).trans (ih (insert a B) (by omega)).symm)
    rw [← sum_sub_distrib] at z
    refine Eq.trans (sum_congr rfl ?_) z
    intro p _
    by_cases d : a ∈ p.val <;> simp [d,disjoint_insert_left,insert_subset_iff]

theorem sepInj (hn : 2*k ≤ n) : faithful (separated (n:=n) (k:=k)) := by
  intro f h p
  have t := mixed hn f h p.val ∅ (by simp [p.property])
  have e (q : Piece n k) : p.val ⊆ q.val ↔ p=q := by
    constructor
    · intro a; exact Subtype.ext (eq_of_subset_of_card_le a (by rw [p.property,q.property]))
    · rintro rfl; exact Subset.rfl
  simpa [e] using t

theorem sepReg : regular (separated (n:=n) (k:=k)) ((n-k).choose k) := by
  intro p
  have c : (univ.filter (fun q : Piece n k => Disjoint p.val q.val)).card = (n-k).choose k := by
    rw [← show (p.valᶜ).card = n-k from by rw [card_compl,Fintype.card_fin,p.property],← card_powersetCard]
    apply card_bij (fun q _ => q.val)
    · intro q h
      rw [mem_powersetCard]
      exact ⟨fun i m => mem_compl.mpr (fun z => disjoint_left.mp (mem_filter.mp h).2 z m),q.property⟩
    · intro x _ y _ e; exact Subtype.ext e
    · intro q h
      obtain ⟨s,e⟩ := mem_powersetCard.mp h
      exact ⟨⟨q,e⟩,mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr (fun _ u v => mem_compl.mp (s v) u)⟩,rfl⟩
  rw [sepRow,← sum_filter,sum_const,c,nsmul_eq_mul,mul_one]

def piecePerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Piece n k) where
  toFun x := ⟨x.val.map σ.toEmbedding,by simp [x.property]⟩
  invFun x := ⟨x.val.map σ.symm.toEmbedding,by simp [x.property]⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

def joinPieces (p q : Piece n k) : (↥p.val ⊕ ↥q.val) → Fin n :=
  Sum.elim Subtype.val Subtype.val

theorem joinInj {p q : Piece n k} (h : separated p q) : Function.Injective (joinPieces p q) := by
  rintro (a|b) (c|d) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · exact (disjoint_left.mp h a.property ((show a.val=d.val from e).symm ▸ d.property)).elim
  · exact (disjoint_left.mp h c.property ((show b.val=c.val from e) ▸ b.property)).elim
  · exact congrArg Sum.inr (Subtype.ext e)

theorem mapPiece {x y : Piece n k} {σ : Equiv.Perm (Fin n)}
    (e : ↥x.val ≃ ↥y.val) (m : ∀ a, σ a.val = (e a).val) :
    piecePerm σ x = y := by
  apply Subtype.ext
  apply eq_of_subset_of_card_le _ (by rw [y.property,(piecePerm σ x).property])
  intro z h
  obtain ⟨i,hi,rfl⟩ := mem_map.mp h
  change σ i ∈ y.val
  rw [m ⟨i,hi⟩]; exact (e _).property

theorem sepArc : arcs (separated (n:=n) (k:=k)) := by
  intro p q u v h g
  let a := Fintype.equivOfCardEq (α:=↥p.val) (β:=↥u.val) (by simp [p.property,u.property])
  let b := Fintype.equivOfCardEq (α:=↥q.val) (β:=↥v.val) (by simp [q.property,v.property])
  let e := Equiv.sumCongr a b
  obtain ⟨σ,s⟩ := Equiv.Perm.exists_extending_pair (joinPieces p q) (joinPieces u v ∘ e)
    (joinInj h) ((joinInj g).comp e.injective)
  refine ⟨piecePerm σ,?_,mapPiece a (fun x => s (.inl x)),mapPiece b (fun x => s (.inr x))⟩
  intro x y
  change Disjoint (x.val.map σ.toEmbedding) (y.val.map σ.toEmbedding) ↔ Disjoint x.val y.val
  simp

theorem sepGood (hn : 2*k ≤ n) : Good (separated (n:=n) (k:=k)) ((n-k).choose k) := by
  refine ⟨fun _ _ h => Disjoint.symm h,?_,sepArc,sepReg,sepInj hn⟩
  exact_mod_cast Nat.choose_pos (show k ≤ n-k by omega)

end NutInc
end
end

section
noncomputable section
open NutInc Nut19 NutPrime Finset
namespace NutBlocks.Directed

theorem fano : Striped Fano.touch := by
  refine ⟨fun _ _ h => h.1,?_⟩
  intro i j k l a b
  obtain ⟨g,h,r,t⟩ := Fano.graph.act a b
  let m := fun u => (g (u,0)).1
  have same (x : Fano.X) : (g x).1=m x.1 := by
    have common : ∀ i j : Fano.F, ∃ k, Fano.support (i+k) ∧ Fano.support (j+k) := by
      decide +kernel
    obtain ⟨w,d,e⟩ := common x.2 0
    let y := (!x.1,w)
    have ne : x.1≠y.1 := by simp [y]
    have u := ((h x y).mpr ⟨ne,d⟩).1
    have v : m x.1 ≠ (g y).1 := ((h (x.1,0) y).mpr ⟨ne,e⟩).1
    generalize (g x).1=p, m x.1=q, (g y).1=z at u v ⊢
    cases p <;> cases q <;> cases z <;> first | rfl | contradiction
  have inj : Function.Injective m := by
    intro x y eq
    by_contra n
    have ne := ((h (x,0) (y,1)).mpr ⟨n,by change Fano.support (0+1)=true;decide⟩).1
    rw [same,same] at ne
    exact ne eq
  exact ⟨g,Equiv.ofBijective m (Finite.injective_iff_bijective.mp inj),h,same,r,t⟩

theorem matching {b : ℕ} : Striped (times (clique Bool) (Eq : Rel (Fin b))) := by
  refine ⟨fun _ _ h => h.1,?_⟩
  intro i j k l a b
  obtain ⟨m,p,q⟩ := Nut19.perm_two a.1 b.1
  let u := Equiv.swap i.2 k.2
  refine ⟨m.prodCongr u,m,fun x y => and_congr m.injective.ne_iff u.injective.eq_iff,
    fun _ => rfl,Prod.ext p (Equiv.swap_apply_left _ _),Prod.ext q ?_⟩
  change u j.2=l.2
  rw [←a.2,←b.2]
  exact Equiv.swap_apply_left _ _

theorem crown : Striped (times (clique Bool) (clique (Fin 4))) := by
  refine ⟨fun _ _ h => h.1,?_⟩
  intro i j k l a b
  obtain ⟨m,p,q⟩ := Nut19.perm_two a.1 b.1
  obtain ⟨v,r,s⟩ := Nut19.perm_two a.2 b.2
  exact ⟨m.prodCongr v,m,fun _ _ => and_congr m.injective.ne_iff v.injective.ne_iff,
    fun _ => rfl,Prod.ext p r,Prod.ext q s⟩

variable {p : ℕ} [Fact p.Prime]

theorem cap3 (o : Odd p) (dvd : 3 ∣ p-1) : marked p 18 := by
  obtain ⟨S,h,d⟩ := available dvd
  have a := cliqueGood (Fin 9) (by simp)
  have b := (cliqueGood Bool (by simp)).timesGood (cliqueGood (Fin 4) (by simp))
  exact small h a (fun _ u => u rfl) b crown o 1 one_ne_zero (by norm_num [d])

theorem cap5 (o : Odd p) (dvd : 5 ∣ p-1) : marked p 20 := by
  obtain ⟨S,h,d⟩ := available dvd
  have ca : Fintype.card (Piece 6 2) = 15 := by
    simp only [Piece,Fintype.card_finset_len,Fintype.card_fin]
    decide
  let : Nonempty (Piece 6 2) := Fintype.card_pos_iff.mp (by omega)
  have a := sepGood (n:=6) (k:=2) (by decide)
  have b := (cliqueGood Bool (by simp)).timesGood (diagGood (Fin 1))
  have no (x : Piece 6 2) (e : separated x x) : False := by
    have u := x.property
    rw [show x.val=∅ from disjoint_self.mp e,Finset.card_empty] at u
    contradiction
  exact small h a no b (matching (b:=1)) o 3 (by norm_num) (by
    rw [show Nat.choose (6-2) 2=6 by decide]
    norm_num [ca,d])

theorem cap7 (o : Odd p) (dvd : 7 ∣ p-1) : marked p 24 := by
  obtain ⟨S,h,d⟩ := available dvd
  have a := cliqueGood (Fin 3) (by simp)
  exact small h a (fun _ u => u rfl) Fano.graph fano o (1/7) (by norm_num)
    (by norm_num [d,Fano.F,ZMod.card])

theorem cap13 (o : Odd p) (dvd : 13 ∣ p-1) : marked p 26 := by
  obtain ⟨S,h,d⟩ := available dvd
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨R,A⟩ := RingIndex.field (p:=13) (k:=2) (by decide) (by decide)
  have q := (cliqueGood Bool (by simp)).timesGood (diagGood (Fin 2))
  exact small h A.good A.simple q matching o 1 one_ne_zero
    (by norm_num [d,ZMod.card])

end NutBlocks.Directed
end
end

section
/-! Uniform positive maximum degree. -/
noncomputable section
open NutInc Nut19 NutBlocks Classical Finset
namespace NutPrime
namespace Cap

theorem diagonal {n : ℕ} [NeZero n] {D E : Rel (ZMod n)} {d e : ℝ}
    {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {R : Rel A} {S : Rel B} {r s : ℝ} (C : Diag.Base D E d e)
    (F : Good R r) (H : Good S s) (t : Diag.clear E S) (o : Odd n)
    (data : Fintype.card A + Fintype.card B = 17 ∧ Diag.balanced A B d e r s ∧
      d*r + Fintype.card B ≤ 20 ∧ e*s + Fintype.card A ≤ 20) :
    marked n 20 := by
  obtain ⟨sum,bal,l,r'⟩ := data
  refine ⟨ZMod n,A,B,inferInstance,inferInstance,inferInstance,ZMod.card _,Fintype.card_pos,
    Fintype.card_pos,sum,productBoard C F H t,productWitness C F H t o sum bal,?_⟩
  have eq : (productBoard C F H t).graph = Diag.graph C F H t := by
    ext x y
    rcases x with ⟨_,_⟩|⟨_,_⟩ <;> rcases y with ⟨_,_⟩|⟨_,_⟩ <;> rfl
  rw [eq]
  intro x
  have b : row (Diag.graph C F H t).Adj (fun _ => 1) x ≤ 20 := by
    rcases x with ⟨i,a⟩|⟨i,b⟩
    · rw [Diag.left,(C.first.timesGood F).reg,sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact l
    rw [Diag.right,(C.second.timesGood H).reg,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact r'
  rw [row,count.cast,mul_one] at b
  exact_mod_cast b

theorem four {n : ℕ} [NeZero n] {D : Rel (ZMod n)}
    (g : RingIndex D 4) (o : Odd n) : marked n 20 :=
  diagonal g.both (diagGood (Fin 1)) (diagGood (Fin 16))
    (fun i _ h => (g.simple i h).elim) o (by norm_num [Diag.balanced])

/-- Reuse the spanning cycle in the product of two odd cycles. -/
theorem composite {n : ℕ} (hn : 3 ≤ n) (o : Odd n) (np : ¬n.Prime) :
    marked n 20 := by
  obtain ⟨u,v,hu,hv,eq⟩ := (Nat.not_prime_iff_exists_mul_eq (show 2 ≤ n by omega)).mp np
  subst n
  obtain ⟨a,b⟩ := Nat.odd_mul.mp o
  have one : u ≠ 1 := fun e => by simp [e] at hv
  have two : v ≠ 1 := fun e => by simp [e] at hu
  have x : 3 ≤ u := by have := Nat.odd_iff.mp a; omega
  have y : 3 ≤ v := by have := Nat.odd_iff.mp b; omega
  let : NeZero u := ⟨by omega⟩
  let : NeZero v := ⟨by omega⟩
  let e := Snake.path u v
  let f := times (near (n:=u)) (near (n:=v))
  have g : Good (fun i j => f (e i) (e j)) (↑(4:ℕ)) := by
    have q := pullback ((oddGood x a).timesGood (oddGood y b)) e
    norm_num at q ⊢
    exact q
  exact four ⟨g,fun i h => plainCycle x _ h.1,Snake.advance u v a⟩ o

open NutBlocks.Small in
theorem tiny : marked 3 24 := by
  refine ⟨T,A,B,inferInstance,inferInstance,inferInstance,ZMod.card _,Fintype.card_pos,
    Fintype.card_pos,by simp [A,B],board,witness,?_⟩
  have lst (x : X) : count (board.L x) ≤ 12 := by
    rw [count.prod]
    apply le_trans (b:=∑ a : A, if a=x.2 then 0 else 3)
    · apply sum_le_sum
      intro i _
      by_cases e : i=x.2
      · simp [e,board,count]
      rw [ite_eq_right e]
      exact (count.le _).trans_eq (ZMod.card _)
    have h : ∑ a : A, (if a=x.2 then 0 else 3 : ℕ)=12 := by
      rw [← sum_erase_add _ _ (mem_univ x.2)]
      rw [sum_congr (s₂:=univ.erase x.2) (g:=fun _ => (3:ℕ)) rfl (fun i hi => ite_eq_right (mem_erase.mp hi).1)]
      simp [A,card_erase_of_mem]
    exact h.le
  have single {Q : T → Prop} (z : T) (u : ∀ i, Q i → i=z) : count Q ≤ 1 := by
    rw [show 1 = count (fun i : T => i=z) by symm; exact card_eq_one.mpr ⟨z,by ext y; simp⟩]
    exact Levels.enlarge u
  rintro (x|y)
  · have r := lst x
    have m : count (board.C x) ≤ 12 := by
      rw [count.prod]
      apply le_trans (b:=∑ _ : B, 1)
      · exact sum_le_sum (fun i _ => single (x.1-offset x.2 i)
          (fun j h => eq_sub_iff_add_eq.mpr (Eq.symm h)))
      simp [B]
    rw [count.sum,Fintype.sum_sum_type]
    have c : count (board.L x)+count (board.C x) ≤ 24 := by omega
    rw [count.sum,count.sum] at c
    exact c
  have r : count (board.R y) ≤ 12 := by
    rw [count.prod]
    apply le_trans (b:=∑ _ : B, 1)
    · exact sum_le_sum (fun i _ => single y.1 (fun j h => h.1.symm))
    simp [B]
  have m : count (board.rev.C y) ≤ 5 := by
    rw [count.prod]
    apply le_trans (b:=∑ _ : A, 1)
    · exact sum_le_sum (fun i _ => single (y.1+offset i y.2) (fun _ h => h))
    simp [A]
  rw [count.sum,Fintype.sum_sum_type]
  have c : count (board.rev.C y)+count (board.R y) ≤ 24 := by omega
  rw [count.sum,count.sum] at c
  exact c

end Cap

def fit (p d : ℕ) :=
  (18 ≤ d ∧ 3 ∣ p-1) ∨ (20 ≤ d ∧ (4 ∣ p-1 ∨ 5 ∣ p-1)) ∨
  (24 ≤ d ∧ 7 ∣ p-1) ∨ (26 ≤ d ∧ 13 ∣ p-1)

theorem fit_marked {p d : ℕ} [Fact p.Prime] (o : Odd p) (h : fit p d) :
    marked p d := by
  rcases h with ⟨t,a⟩|⟨t,a|a⟩|⟨t,a⟩|⟨t,a⟩
  · exact (Directed.cap3 o a).mono t
  · obtain ⟨_,g⟩ := RingIndex.field (p:=p) (k:=2) (by decide) a
    exact (Cap.four g o).mono t
  · exact (Directed.cap5 o a).mono t
  · exact (Directed.cap7 o a).mono t
  exact (Directed.cap13 o a).mono t

theorem marked_positive {n : ℕ} (odd : Odd n) (large : 3 ≤ n) (ok : NutBlocks.allowed n) :
    marked n 26 := by
  by_cases np : n.Prime
  swap
  · exact (Cap.composite large odd np).mono (by decide)
  let : Fact n.Prime := ⟨np⟩
  by_cases a : n=3
  · subst n; exact Cap.tiny.mono (by decide)
  apply fit_marked odd
  unfold fit
  unfold allowed at ok
  rcases ok with e|e|e|e|e|e|e <;> first | contradiction | omega

theorem sharp_positive {n : ℕ} (odd : Odd n) (large : 3 ≤ n) (ok : NutBlocks.allowed n) :
    boundedOrder (17*n) 26 := (marked_positive odd large ok).physical

end NutPrime
end
end

section
namespace NutBlocks

/-- Exact classification for groups preserving seventeen monochromatic cells
of equal size. The vertex and edge counts in admits are for the full group. -/
theorem classification (n : ℕ) (hn : 3 ≤ n) (o : Odd n) :
    admits n ↔ allowed n := by
  exact ⟨necessary hn o,fun h => (NutPrime.marked_positive o hn h).cells⟩

theorem construct (n : ℕ) (hn : 3 ≤ n) (o : Odd n) (h : allowed n) :
    Nut19.ExistsNutOfOrder (17*n) :=
  order_of_admits ((classification n hn o).mpr h)

theorem check23 : ¬admits 23 := by
  rw [classification 23 (by decide) (by decide)]
  unfold allowed
  decide +kernel

theorem check167 : ¬admits 167 := by
  rw [classification 167 (by decide) (by decide)]
  unfold allowed
  decide +kernel

theorem check3 : admits 3 := Small.exception

end NutBlocks
end

section
/-! The bounded-degree dichotomy, its optimal cap, and two infinite
progressions. No symmetry or degree regularity is prescribed on the
negative side except the two orbit counts and the upper degree bound. -/
open NutBlocks
namespace NutPrime
variable {n d b : ℕ}

theorem boundedOrder.mono (h : boundedOrder n d) (e : d ≤ b) : boundedOrder n b := by
  obtain ⟨W,fin,t,G,nut,v,q,a⟩ := h
  exact ⟨W,fin,t,G,nut,v,q,fun x => (a x).trans e⟩

theorem dichotomy (odd : Odd n) (c : 26≤d) (big : 2*(2*d+1)^17<n) :
    boundedOrder (17*n) d ↔ allowed n := by
  have := sufficient_room (by omega : 8≤d) big
  exact ⟨large_necessary (by omega) big,fun h => (sharp_positive odd (by omega) h).mono c⟩

theorem rigidity (odd : Odd n) (c : 26≤d) (big : 2*(2*d+1)^17<n) :
    boundedOrder (17*n) d ↔ admits n := by
  have := sufficient_room (by omega : 8≤d) big
  exact (dichotomy odd c big).trans (classification n (by omega) odd).symm

theorem exact26 {p : ℕ} (h : sparse p) (z : 13 ∣ p-1) (big : 2*51^17<p) :
    boundedOrder (17*p) 26 ∧ ¬boundedOrder (17*p) 25 := by
  have o := h.1.odd_of_ne_two (by omega)
  have a : allowed p := by unfold allowed; tauto
  exact ⟨sharp_positive o (by omega) a,no25 h big⟩

theorem many26 (B : ℕ) : ∃ p > B, p.Prime ∧ Odd p ∧ p % 5460=443 ∧
    allowed p ∧ boundedOrder (17*p) 26 ∧ ¬boundedOrder (17*p) 25 := by
  obtain ⟨p,gt,pr,e⟩ := Nat.forall_exists_prime_gt_and_modEq (B+2*51^17)
    (q:=5460) (a:=443) (by decide) (by decide)
  change p % 5460 = 443 % 5460 at e
  have s : sparse p := ⟨pr,by omega,by omega,by omega,by omega⟩
  have z : 13 ∣ p-1 := by omega
  exact ⟨p,by omega,pr,pr.odd_of_ne_two (by omega),e,(by unfold allowed;tauto),
    exact26 s z (by omega)⟩

theorem optimal (d : ℕ) :
    (∀ n : ℕ, 3≤n → Odd n → allowed n → boundedOrder (17*n) d) ↔ 26 ≤ d := by
  constructor
  · intro h
    obtain ⟨p,g,_,o,_,a,_,u⟩ := many26 3
    by_contra! small
    exact u ((h p g.le o a).mono (by omega))
  exact fun c _ m o a => (sharp_positive o m a).mono c

theorem exceptional_primes (B d : ℕ) :
    ∃ p > B, p.Prime ∧ Odd p ∧ p % 5460=5459 ∧ ¬ allowed p ∧ ¬ boundedOrder (17*p) d := by
  obtain ⟨p,gt,pr,e⟩ := Nat.forall_exists_prime_gt_and_modEq (B+2*(2*(d+26)+1)^17)
    (q:=5460) (a:=5459) (by decide) (by decide)
  change p % 5460 = 5459 % 5460 at e
  have no : ¬allowed p := by unfold allowed;push Not;exact ⟨pr,by omega,by omega,
    by omega,by omega,by omega,by omega⟩
  exact ⟨p,by omega,pr,pr.odd_of_ne_two (by omega),e,no,fun a =>
    no (large_necessary (d:=d+26) (by omega) (by omega) (a.mono (by omega)))⟩

end NutPrime
end

section
/-! Exact minimum degree caps, including every smaller exceptional possibility. -/
open NutBlocks
namespace NutPrime
variable {p d : ℕ}

theorem classified (pr : p.Prime) (room : 2*(2*max d 8+1)^17<p) :
    boundedOrder (17*p) d ↔ fit p d := by
  let : Fact p.Prime := ⟨pr⟩
  have l := sufficient_room (le_max_right ..) room
  have o := pr.odd_of_ne_two (by omega)
  refine ⟨fun h => ?_,fun f => (fit_marked o f).physical⟩
  have cap := h.mono (le_max_left d 8)
  by_cases c : 26≤d
  · have v := large_necessary (le_max_right ..) room cap
    unfold fit
    rcases v with w|w|w|w|w|w|w <;> first | contradiction | omega
  obtain ⟨W,fin,n,G,nut,⟨i,j,k⟩,ed,width⟩ := h
  obtain ⟨odd,R,_⟩ := obtain_deck n ⟨i,j,k⟩ nut ed
    (d:=max d 8) (fun x => (width x).trans (le_max_left ..)) pr (le_max_right ..) room
  exact R.small_bound odd width (by omega)

theorem marked_iff (pr : p.Prime) (room : 2*(2*max d 8+1)^17<p) :
    marked p d ↔ boundedOrder (17*p) d := by
  let : Fact p.Prime := ⟨pr⟩
  have l := sufficient_room (le_max_right ..) room
  exact ⟨marked.physical,fun h => fit_marked (pr.odd_of_ne_two (by omega))
    ((classified pr room).mp h)⟩

theorem exact_case (pr : p.Prime) (room : 2*51^17<p) (t : d≤26)
    (ok : fit p d) (bad : ¬fit p (d-1)) :
    marked p d ∧ ¬boundedOrder (17*p) (d-1) := by
  let : Fact p.Prime := ⟨pr⟩
  have b : 2*(2*max (d-1) 8+1)^17<p := by
    apply lt_of_le_of_lt _ room
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  exact ⟨fit_marked (pr.odd_of_ne_two (by omega)) ok,fun h => bad ((classified pr b).mp h)⟩

theorem each_minimum (B d : ℕ) (t : d=18 ∨ d=20 ∨ d=24 ∨ d=26) :
    ∃ p>B, p.Prime ∧ Odd p ∧ marked p d ∧ ¬boundedOrder (17*p) (d-1) := by
  let a := if d=18 then 19 else if d=20 then 41 else if d=24 then 239 else 443
  have cop : Nat.Coprime a 5460 := by
    rcases t with rfl|rfl|rfl|rfl <;> unfold a <;> decide
  obtain ⟨p,g,pr,e⟩ := Nat.forall_exists_prime_gt_and_modEq (B+2*51^17)
    (q:=5460) (a:=a) (by decide) cop
  change p%5460 = a%5460 at e
  refine ⟨p,by omega,pr,pr.odd_of_ne_two (by omega),exact_case pr (by omega) (by omega) ?_ ?_⟩ <;>
    rcases t with rfl|rfl|rfl|rfl <;> norm_num [a] at e <;> unfold fit <;> omega

end NutPrime
end

section
/-! When the singleton label carries a cycle, right edges have just
two possible target coordinates per cell. -/
noncomputable section
open NutInc Nut19 Finset Classical
namespace NutBlocks.Board
open PrimeMotion
variable {I A B : Type} {D : Board I A B} {p : ℕ} [Fact p.Prime]

theorem signs (N : D.Numbering p) (a : A) (h : 4<p)
    {u : FibrePerm I A} {v : FibrePerm I B} (m : D.Motion u v)
    (fix : u.2 a=a) (two : (N.innerSteps a a).card=2) (x y : ZMod p) :
    let t := N.atCell m.first a
    t y - t x=y-x ∨ t y - t x=x-y := by
  let S := N.innerSteps a a
  have no : 0 ∉ S := fun e => D.li _ (mem_filter.mp e).2
  have pr : Proper S := ⟨by unfold S;omega,no,by unfold S;omega⟩
  let t := N.atCell m.first a
  have act : acts S t := by
    intro i j
    have move (z : ZMod p) : u.1 (N.vertex a z)=N.vertex a (t z) :=
      (N.carry m.first a z).trans (by rw [fix])
    change _ ∈ N.innerSteps a a ↔ _ ∈ N.innerSteps a a
    rw [N.inner,N.inner,←move,←move,m.left]
  obtain ⟨w,b,_,e⟩ := small pr act
  obtain ⟨z,f⟩ := card_pos.mp pr.pos
  have nz : z≠0 := fun q => no (q ▸ f)
  have g : -z ∈ S := by
    have g := D.ls (show D.L (N.vertex a 0) (N.vertex a z) from (mem_filter.mp f).2)
    simpa only [zero_sub] using (N.inner a a z 0).mpr g
  have nd : z≠-z := by
    intro eq
    have de := (eq_neg_iff_add_eq_zero.mp eq)
    rw [←two_mul] at de
    have ng : (2:ZMod p)≠0 := by
      rw [← Nat.cast_ofNat,ne_eq,CharP.cast_eq_zero_iff (ZMod p) p]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact mul_ne_zero ng nz de
  have pair : S={z,-z} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset f (singleton_subset_iff.mpr g))
      (by simp [S,two,nd])
  have wz : w*z ∈ S := by
    have t₁ := (act 0 z).mpr (by rwa [sub_zero])
    simpa only [e,mul_zero,zero_add,add_sub_cancel_right] using t₁
  simp only [pair,mem_insert,mem_singleton] at wz
  change t y - t x=y-x ∨ t y - t x=x-y
  rw [e,e]
  rcases wz with wz|wz
  · have a : w=1 := mul_right_cancel₀ nz (wz.trans (one_mul _).symm)
    left;rw [a];ring
  · have a : w= -1 := mul_right_cancel₀ nz (wz.trans (neg_one_mul _).symm)
    right;rw [a];ring

variable [Fintype I]

private theorem unique_row {X : Type} [Fintype X] {P : X → Prop} (h : count P=1)
    {x y : X} (a : P x) (b : P y) : x=y := by
  obtain ⟨z,el⟩ := card_eq_one.mp h
  have aux (u : X) (f : P u) : u=z :=
    mem_singleton.mp (el ▸ (show u ∈ univ.filter P from mem_filter.mpr ⟨mem_univ _,f⟩))
  exact (aux x a).trans (aux y b).symm

theorem from_cycle [Fintype A] (N : D.Numbering p) (one : Fintype.card A = 1)
    (a : A) (h : 4<p) (load : D.Load 2) (pat : D.Pattern)
    (U : D.Uniform 1) (V : D.rev.Uniform 1) (x : I × B) (b : B) :
    D.rev.within x b ≤ 2 := by
  have sing := Fintype.card_le_one_iff.mp one.le
  have two : (N.innerSteps a a).card = 2 := by
    obtain ⟨⟨i,d⟩,⟨j,e⟩,g⟩ := pat.left.1
    rw [sing d a,sing e a] at g
    have present : D.shadow a a := ⟨i,j,g⟩
    have w := load (i,a) a
    rw [N.rows] at w
    exact w.trans (ite_eq_left present)
  have partner (y : I × B) : ∃ z, D.C (N.vertex a z) y := by
    obtain ⟨⟨i,d⟩,e⟩ := pat.atRight y
    rw [sing d a] at e
    obtain ⟨z,rfl⟩ := (N.left a).surjective i
    exact ⟨z,e⟩
  choose f adj using partner
  have via {u : FibrePerm I A} {v : FibrePerm I B} (m : D.Motion u v) (z : I × B) :
      f (v.1 z)=N.atCell m.first a (f z) := by
    have j := (m.mixed _ _).mpr (adj z)
    rw [N.carry m.first,sing (u.2 a) a] at j
    apply (N.left a).injective
    exact unique_row (V (v.1 z) a) (adj (v.1 z)) j
  obtain ⟨q,t,r⟩ := pat.right.1
  let d := f t - f q
  apply le_trans (b:=({d,-d} : Finset (ZMod p)).card)
  · apply card_le_card_of_injOn (fun i => f (i,b)-f x)
    · intro i j
      obtain ⟨v,u,m,o⟩ := pat.right.2 r (mem_filter.mp j).2
      have z := signs N a h m.rev (sing _ _) two (f q) (f t)
      change N.atCell m.rev.first a (f t)-N.atCell m.rev.first a (f q)=_ ∨
             N.atCell m.rev.first a (f t)-N.atCell m.rev.first a (f q)=_ at z
      rw [←via m.rev,←via m.rev] at z
      simp only [d,Finset.mem_coe,mem_insert,mem_singleton,neg_sub]
      rcases o with ⟨l,k⟩|⟨l,k⟩ <;> rw [l,k] at z
      · exact z
      · rcases z with z|z
        · right;linear_combination -z
        · left;linear_combination -z
    · intro i _ j _ e
      have eq : f (i,b) = f (j,b) := sub_left_inj.mp e
      have w := adj (i,b)
      rw [eq] at w
      exact unique_row (U (N.vertex a (f (j,b))) b) w (adj (j,b))
  · exact (card_insert_le _ _).trans (by simp)

end NutBlocks.Board
end
end

section
/-! The only cheap pattern evading both arithmetical tests would have
one left cell, degree two, and more than two targets per right cell. -/
namespace NutPrime
open NutBlocks

def cost (m k : ℕ) : Bool :=
  let t := 17-m
  let l := m*t/k
  !decide (k*l=m*t ∧ 2∣m*k ∧ 2∣t*l) ||
  (List.range (m+1)).all fun r =>
    !admissible m r || !decide (r∣k) ||
    (List.range (t+1)).all fun s =>
      !admissible t s || !decide (s∣l) ||
        decide ((m=1 → k/r=2 → l/s≤2) → priced (Nat.lcm (k/r) (l/s)) (k+t))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem cost_checked : (List.range 16).all
    (fun i => (List.range 9).all (fun j => cost (i+1) (i+1+j))) = true := by
  decide +kernel

variable {m t k l r s a b : ℕ}

theorem cell_cost (lm : 0<m) (lt : 0<t) (sum : m+t=17)
    (big : m≤k) (lim : k+t≤25) (prod : k*l=m*t) (e : Even (m*k)) (f : Even (t*l))
    (ar : admissible m r) (as' : admissible t s) (ka : k=r*a) (lb : l=s*b)
    (corner : m=1 → a=2 → b≤2) : priced (Nat.lcm a b) (k+t) := by
  have len {m r : ℕ} (h : admissible m r) (p : 0<m) : 0<r ∧ r<m+1 := by
    have q := of_decide_eq_true h
    exact ⟨q.1,by have := q.2.1; omega⟩
  have u := len ar lm
  have v := len as' lt
  have x := List.all_eq_true.mp cost_checked (m-1) (List.mem_range.mpr (by omega))
  have y := List.all_eq_true.mp x (k-m) (List.mem_range.mpr (by omega))
  have eq : m*t/k=l := by rw [← prod,Nat.mul_div_cancel_left _ (by omega : 0<k)]
  rw [show m-1+1=m by omega,show m+(k-m)=k by omega,cost,show 17-m=t by omega,eq] at y
  have z : k*l=m*t ∧ 2∣m*k ∧ 2∣t*l := ⟨prod,even_iff_two_dvd.mp e,even_iff_two_dvd.mp f⟩
  simp only [decide_eq_true z,Bool.not_true,Bool.false_or] at y
  have c := List.all_eq_true.mp y r (List.mem_range.mpr u.2)
  simp only [ar,decide_eq_true (show r∣k from ⟨a,ka⟩),Bool.not_true,Bool.false_or] at c
  have j := List.all_eq_true.mp c s (List.mem_range.mpr v.2)
  simp only [as',decide_eq_true (show s∣l from ⟨b,lb⟩),Bool.not_true,Bool.false_or,
    decide_eq_true_eq,show k/r=a by rw [ka,Nat.mul_div_cancel_left _ u.1],
    show l/s=b by rw [lb,Nat.mul_div_cancel_left _ v.1]] at j
  exact j corner
end NutPrime
end

section
/-! Prime cells above seventeen give exact bounds at every degree. -/
noncomputable section
open Nut19 NutBlocks NutInc NutDensity NutPrime Classical Finset
namespace NutBlocks.Board

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
  {D : Board I A B} {p d k l : ℕ}

omit [Fintype B] in
theorem product_even (o : Odd (Fintype.card I)) (e : ∀ x, count (D.L x) = k) :
    Even (Fintype.card A * k) := by
  rcases Nat.even_or_odd (Fintype.card A) with h|h
  · exact h.mul_right _
  have w : Odd (Fintype.card (I × A)) := by rw [Fintype.card_prod]; exact o.mul h
  let R : SimpleGraph (I × A) := ⟨D.L,⟨fun _ _ r => D.ls r⟩,⟨D.li⟩⟩
  exact (degree_even (G:=R) w e).mul_left _

variable [Nonempty A] [Nonempty B] [Nonempty I]

theorem cell_apply [Fact p.Prime] (one : 17<p) (oi : Odd (Fintype.card I))
    (m : D.Pattern) (n : IsNut D.graph) (N : D.Numbering p)
    (sum : Fintype.card A+Fintype.card B=17)
    (U : D.Uniform 1) (V : D.rev.Uniform 1)
    (left : ∀ x, count (D.L x)=k) (right : ∀ y, count (D.R y)=l)
    (big : Fintype.card A≤k) (lim : k+Fintype.card B≤25)
    (prod : k*l=Fintype.card A*Fintype.card B) :
    priced (p-1) (k+Fintype.card B) := by
  have ma : 0<Fintype.card A := Fintype.card_pos
  have mb : 0<Fintype.card B := Fintype.card_pos
  obtain ⟨a,_,da,la⟩ := N.load m (by decide) (by omega) U
  obtain ⟨b,pb,db,lb⟩ := N.rev.load m.rev (by decide) (by omega) V
  obtain ⟨r,sr⟩ := m.shape
  obtain ⟨s,ss⟩ := m.rev.shape
  obtain ⟨x⟩ := (inferInstance : Nonempty (I × A))
  obtain ⟨y⟩ := (inferInstance : Nonempty (I × B))
  have eq := (left x).symm.trans (la.total sr x)
  have eq' := (right y).symm.trans (lb.total ss y)
  have q : Nat.Prime p := Fact.out
  have hp := q.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ma (show Fintype.card A < p by omega))
  have hq := q.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mb (show Fintype.card B < p by omega))
  have cop := (hp.mul_right hq).symm
  rw [←prod] at cop
  have dv : Nat.lcm a b ∣ p-1 :=
    Nat.lcm_dvd ((cop.of_dvd_left ((show a∣k by rw [eq];exact dvd_mul_left ..).trans
      (dvd_mul_right ..))).dvd_of_dvd_mul_left da)
      ((cop.of_dvd_left ((show b∣l by rw [eq'];exact dvd_mul_left ..).trans
        (dvd_mul_left ..))).dvd_of_dvd_mul_left db)
  apply priced.mono _ dv le_rfl
  refine cell_cost ma mb sum big lim prod (product_even (D:=D) oi left)
    (product_even (D:=D.rev) oi right) (sr.admissible_degree (nonsingular la V sr n))
    (ss.admissible_degree (nonsingular lb U ss (revNut n))) eq eq' ?_
  intro single ha
  subst a
  have w := tiny_dvd m.rev pb lb (from_cycle N single x.2 (by omega) la m U V)
  exact Nat.le_of_dvd (by decide) w

theorem cell_necessary [Fact p.Prime] (one : 17<p)
    (m : D.Pattern) (n : IsNut D.graph) (hi : Fintype.card I=p)
    (sum : Fintype.card A+Fintype.card B=17) (maxD : NutPrime.within D.graph d)
    (small : d≤25) : priced (p-1) d := by
  have ma : 0<Fintype.card A := Fintype.card_pos
  have mb : 0<Fintype.card B := Fintype.card_pos
  have cop : Nat.Coprime (Fintype.card A) (Fintype.card B) := by
    rw [← Nat.coprime_add_self_left,sum]
    exact (show Nat.Prime 17 by decide).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt mb (by omega))
  have q : Nat.Prime p := Fact.out
  have oi : Odd (Fintype.card I) := hi.symm ▸ q.odd_of_ne_two (by omega)
  have o : Odd (Fintype.card (NutBlocks.V I A B)) := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,← mul_add,sum]
    exact oi.mul (by decide)
  have hp := q.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ma (show Fintype.card A < p by omega))
  have hq := q.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mb (show Fintype.card B < p by omega))
  obtain ⟨c,u⟩ := m.uniform (by rw [Fintype.card_prod,hi];exact hq.mul_left cop)
  obtain ⟨c',v⟩ := m.rev.uniform (by rw [Fintype.card_prod,hi];exact hp.mul_left cop.symm)
  obtain rfl : c=c' := u.eq v
  obtain ⟨pos,lt⟩ := proper m n o u v
  obtain ⟨N⟩ := numbering m hi (by omega) (by omega) pos (by omega) u v
  obtain ⟨x⟩ := (inferInstance : Nonempty (I × A))
  obtain ⟨y⟩ := (inferInstance : Nonempty (I × B))
  have L : count (D.L x)+ Fintype.card B*c ≤ d := by
    rw [←u.total x,count.sum,count.sum]
    have t := maxD (.inl x)
    rw [count.sum,Fintype.sum_sum_type] at t
    exact t
  have R : count (D.R y)+ Fintype.card A*c ≤ d := by
    rw [←v.total y,add_comm,count.sum,count.sum]
    have t := maxD (.inr y)
    rw [count.sum,Fintype.sum_sum_type] at t
    exact t
  have e := balance m n o u v x y
  have prod : count (D.L x)*count (D.R y) = Fintype.card B*c*(Fintype.card A*c) :=
    e.trans (by ring)
  have c1 := (mixed_one mb (Nat.mul_pos mb pos) sum cop (by ring) prod (by omega) (by omega)).1
  have un : c=1 := Nat.eq_of_mul_eq_mul_left mb (c1.trans (Nat.mul_one _).symm)
  subst c
  simp only [mul_one] at L R e
  have left (a) : count (D.L a)=count (D.L x) := by
    obtain ⟨f,g,h,w⟩ := m.trans a x
    rw [←w]
    exact count.relabel f.1 (h.left _)
  have right (a) : count (D.R a)=count (D.R y) := by
    obtain ⟨f,g,h,w⟩ := m.rev.trans a y
    rw [←w]
    exact count.relabel f.1 (h.left _)
  by_cases b : Fintype.card A ≤ count (D.L x)
  · exact (cell_apply one oi m n N sum u v left right b (L.trans small) e).mono dvd_rfl L
  have w : Fintype.card B ≤ count (D.R y) := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_lt_of_lt (not_le.mp b) h).ne e
  exact (cell_apply one oi m.rev (revNut n) N.rev (by omega) v u right left w (R.trans small)
    (by rw [mul_comm,e,mul_comm])).mono dvd_rfl R
end NutBlocks.Board
namespace NutPrime
theorem marked_exact {p d : ℕ} (pr : p.Prime) (one : 17<p) : marked p d ↔ fit p d := by
  let : Fact p.Prime := ⟨pr⟩
  have o := pr.odd_of_ne_two (by omega)
  refine ⟨fun h => ?_,fit_marked o⟩
  by_cases b : 26≤d
  · have v := (classification p (by omega) o).mp h.cells
    unfold fit
    rcases v with w|w|w|w|w|w|w <;> first | contradiction | omega
  obtain ⟨I,A,B,fi,fa,fb,i,a,t,sum,D,⟨m,n,_⟩,w⟩ := h
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let : Nonempty A := Fintype.card_pos_iff.mp a
  let : Nonempty B := Fintype.card_pos_iff.mp t
  exact Board.cell_necessary one m n i sum w (by omega)
end NutPrime
end
end

section
/-! No lower hypothesis on the prescribed degree cap. -/
noncomputable section
open Nut19 NutBlocks NutDensity Finset Classical
namespace NutPrime

theorem cyclic_chart {W I : Type} [Fintype W] [Fintype I] {G : SimpleGraph W}
    {p d : ℕ} (prime : p.Prime) (large : 2*(2*d+1)^Fintype.card I<p)
    (o : I) (pos : 0<d) (connect : Irred G) (cap : within G d)
    (e : I × ZMod p ≃ W)
    (shift : ∀ i j z w a, G.Adj (e (i,z+a)) (e (j,w+a)) ↔ G.Adj (e (i,z)) (e (j,w))) :
    ∃ f : W → ZMod p, (∀ i z, f (e (i,z))=f (e (i,0))+z) ∧
    ∀ g : G ≃g G, ∃ u b : ZMod p, u≠0 ∧ ∀ x, f (g x)=u*f x+b := by
  let : Fact p.Prime := ⟨prime⟩
  let T : Rails G I p := ⟨e,shift⟩
  obtain ⟨f,l,h⟩ := polynomial_chart T o connect cap pos large
  refine ⟨f,fun i z => ?_,h⟩
  have eq := l (T.e (i,0)) z
  rw [T.go,zero_add,mul_one] at eq
  exact eq

theorem prime_floor {p d : ℕ} (pr : p.Prime) (big : 17<p) (small : d≤8) :
    ¬ boundedOrder (17*p) d := by
  rintro ⟨W,fin,n,G,nut,⟨i,j,k⟩,_,cap⟩
  let C : Colours G := ⟨i,j,k⟩
  let o : Odd (Fintype.card W) := by rw [n];exact Odd.mul (by decide) (pr.odd_of_ne_two (by omega))
  let : Fact p.Prime := ⟨pr⟩
  have f := both_parts C n o nut cap (p:=p) (s:=17) (by omega)
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have g := both_parts C (n.trans (mul_comm _ _)) o nut cap (p:=17) (s:=p) (by omega)
  have cop : Nat.Coprime 17 p := (pr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) big)).symm
  have t := C.card 0 1 (by decide)
  have : Nonempty (C.Part 0) := C.full _
  have : Nonempty (C.Part 1) := C.full _
  have h := Nat.le_of_dvd (Fintype.card_pos (α:=C.Part 0)) (cop.mul_dvd_of_dvd_of_dvd g f)
  have := Fintype.card_pos (α:=C.Part 1)
  omega

theorem sharp_order {p d : ℕ} (pr : p.Prime) (big : 17<p)
    (room : 2*(2*d+1)^17<p) : boundedOrder (17*p) d ↔ fit p d := by
  by_cases c : 8≤d
  · have adj : ∀ z : ℕ, z=d → 2*(2*z+1)^17 < p := fun z e => e.symm ▸ room
    exact classified (d:=d) pr (adj _ (max_eq_left c))
  exact iff_of_false (prime_floor pr big (by omega)) (by unfold fit;omega)

end NutPrime
end
end
