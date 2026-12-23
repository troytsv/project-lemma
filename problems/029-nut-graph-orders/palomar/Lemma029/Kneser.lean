module

public import Lemma029.Family
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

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
