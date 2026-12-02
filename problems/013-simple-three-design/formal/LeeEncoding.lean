import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Design16.LeeEncoding

open Finset
open scoped BigOperators

/-- The shortest cyclic distance between two symbols in the five-cycle. -/
def symbolDistance (a b : Fin 5) : ℕ := min (a - b).val (b - a).val

/-- Lee distance on words in the five-letter alphabet. -/
def wordDistance {n : ℕ} (x y : Fin n → Fin 5) : ℕ :=
  ∑ d, symbolDistance (x d) (y d)

/-- The edge starting at `k` in the five-cycle joins packets `k` and `k+1`. -/
def onEdge (a k : Fin 5) : Prop := a = k ∨ a = k + 1

instance instDecidableOnEdge (a k : Fin 5) : Decidable (onEdge a k) := by
  unfold onEdge
  infer_instance

/-- The number of edges containing both given symbols is two minus Lee distance. -/
theorem symbol_count (a b : Fin 5) :
    (univ.filter fun k => onEdge a k ∧ onEdge b k).card + symbolDistance a b = 2 := by
  have exactTable : ∀ a b : Fin 5,
      (univ.filter fun k => onEdge a k ∧ onEdge b k).card + symbolDistance a b = 2 := by decide
  exact exactTable a b

variable {Point : Type*} [Fintype Point] [DecidableEq Point] {n : ℕ}

/-- Each point has its packet label on each day. The physical block is the union
of the points with the two adjacent packet labels. -/
def block (packet : Fin n → Point → Fin 5) (d : Fin n) (k : Fin 5) : Finset Point :=
  univ.filter fun x => onEdge (packet d x) k

/-- The collection of all physical adjacent-packet unions. -/
def blocks (packet : Fin n → Point → Fin 5) : Finset (Finset Point) :=
  univ.image fun q : Fin n × Fin 5 => block packet q.1 q.2

omit [DecidableEq Point] in
theorem mem_block (packet : Fin n → Point → Fin 5) (d : Fin n) (k : Fin 5) (x : Point) :
    x ∈ block packet d k ↔ onEdge (packet d x) k := by
  simp [block]

/-- Across any number of days, physical co-incidences plus Lee distance equal
twice the number of days, provided the indexed physical blocks are distinct. -/
theorem physical_count_add_distance (packet : Fin n → Point → Fin 5)
    (hDistinct : Function.Injective (fun q : Fin n × Fin 5 => block packet q.1 q.2))
    (x y : Point) :
    ((blocks packet).filter fun B => x ∈ B ∧ y ∈ B).card +
      wordDistance (fun d => packet d x) (fun d => packet d y) = 2 * n := by
  have hcount :
      ((blocks packet).filter fun B => x ∈ B ∧ y ∈ B).card =
        ∑ d, (univ.filter fun k => onEdge (packet d x) k ∧ onEdge (packet d y) k).card := by
    unfold blocks
    rw [filter_image, card_image_of_injective _ hDistinct, card_filter, Fintype.sum_prod_type]
    simp only [mem_block, ← card_filter]
  rw [hcount, wordDistance, ← sum_add_distrib]
  simp [symbol_count, Nat.mul_comm]

/-- In seven days, five common blocks are equivalent to Lee distance nine. -/
theorem distance_nine_iff (packet : Fin 7 → Point → Fin 5)
    (hDistinct : Function.Injective (fun q : Fin 7 × Fin 5 => block packet q.1 q.2))
    (x y : Point) :
    wordDistance (fun d => packet d x) (fun d => packet d y) = 9 ↔
      ((blocks packet).filter fun B => x ∈ B ∧ y ∈ B).card = 5 := by
  have h := physical_count_add_distance packet hDistinct x y
  omega

private theorem pentagon_word_pattern (w : Fin 5 → Bool)
    (hno : ∀ k, w k = true → w (k+1) = false)
    (hcover : ∀ k, w k = true ∨ w (k+1) = true ∨ w (k+2) = true) :
    ∃ a : Fin 5, ∀ k, w (2*k) = true ↔ onEdge a k := by
  have table : ∀ w : Fin 5 → Bool,
      (∀ k, w k = true → w (k+1) = false) →
      (∀ k, w k = true ∨ w (k+1) = true ∨ w (k+2) = true) →
      ∃ a : Fin 5, ∀ k, w (2*k) = true ↔ onEdge a k := by decide
  exact table w hno hcover

/-- Ordered physical blocks in a pentagonal disjointness component determine five
packet labels. The index 2*k converts from disjointness order to packet-edge order. -/
theorem pentagon_encoding (P : Fin 5 → Finset (Fin 15))
    (hsize : ∀ k, (P k).card = 6)
    (hadj : ∀ k, Disjoint (P k) (P (k+1)))
    (hnear : ∀ k, (P k ∩ P (k+2)).card ≤ 3) :
    ∃ label : Fin 15 → Fin 5, ∀ x k, x ∈ P (2*k) ↔ onEdge (label x) k := by
  have cover (k : Fin 5) : P (k+1) ∪ (P k ∪ P (k+2)) = univ := by
    have adj : Disjoint (P (k+1)) (P (k+2)) := by
      have step : ∀ k : Fin 5, k+1+1 = k+2 := by decide
      simpa only [step] using hadj (k+1)
    have hm : Disjoint (P (k+1)) (P k ∪ P (k+2)) :=
      disjoint_union_right.mpr ⟨(hadj k).symm,adj⟩
    have hcount := card_union_add_card_inter (P k) (P (k+2))
    have htotal := card_union_of_disjoint hm
    have hcap := hnear k
    rw [hsize, hsize] at hcount
    rw [hsize] at htotal
    apply eq_of_subset_of_card_le (subset_univ _)
    have hcard : (univ : Finset (Fin 15)).card = 15 := by simp
    rw [hcard]
    omega
  have individually : ∀ x : Fin 15, ∃ a : Fin 5, ∀ k, x ∈ P (2*k) ↔ onEdge a k := by
    intro x
    let w : Fin 5 → Bool := fun k => decide (x ∈ P k)
    obtain ⟨a, ha⟩ := pentagon_word_pattern w (fun k hk => by
      have hx : x ∈ P k := of_decide_eq_true hk
      have hx' : x ∉ P (k+1) := fun h => disjoint_left.mp (hadj k) hx h
      simp [w,hx']) (fun k => by
        have hx : x ∈ P (k+1) ∪ (P k ∪ P (k+2)) := by rw [cover]; exact mem_univ _
        simp only [mem_union] at hx
        simpa [w, or_comm, or_left_comm] using hx)
    exact ⟨a, fun k => by simpa [w] using ha k⟩
  classical
  choose label proof using individually
  exact ⟨label,proof⟩

/-- Seven ordered physical pentagons with pair index five give fifteen distinct
Lee words at mutual distance nine, preserving every physical block. -/
theorem physical_pentagon_code (P : Fin 7 → Fin 5 → Finset (Fin 15))
    (hsize : ∀ d k, (P d k).card = 6)
    (hadj : ∀ d k, Disjoint (P d k) (P d (k+1)))
    (hnear : ∀ d k, (P d k ∩ P d (k+2)).card ≤ 3)
    (hDistinct : Function.Injective (fun q : Fin 7 × Fin 5 => P q.1 q.2))
    (hPair : ∀ x y : Fin 15, x ≠ y →
      (((univ : Finset (Fin 7 × Fin 5)).image (fun q => P q.1 q.2)).filter
        fun B => x ∈ B ∧ y ∈ B).card = 5) :
    ∃ code : Fin 15 → Fin 7 → Fin 5, Function.Injective code ∧
      (∀ d k, P d (2*k) = block (fun d x => code x d) d k) ∧
      (∀ x y : Fin 15, x ≠ y → wordDistance (code x) (code y) = 9) := by
  classical
  have encoded (d : Fin 7) := pentagon_encoding (P d) (hsize d) (hadj d) (hnear d)
  choose packet hpacket using encoded
  have equal (d : Fin 7) (k : Fin 5) : P d (2*k) = block packet d k := by
    ext x
    rw [mem_block]
    exact hpacket d x k
  have twice : Function.Injective (fun k : Fin 5 => 2*k) := by decide
  have ib : Function.Injective (fun q : Fin 7 × Fin 5 => block packet q.1 q.2) := by
    intro a b he
    change block packet a.1 a.2 = block packet b.1 b.2 at he
    rw [← equal, ← equal] at he
    have same : (a.1,2*a.2) = (b.1,2*b.2) := hDistinct he
    have day := congrArg (fun q : Fin 7 × Fin 5 => q.1) same
    have slot := congrArg (fun q : Fin 7 × Fin 5 => q.2) same
    exact Prod.ext day (twice slot)
  have back : ∀ k : Fin 5, 2*(3*k)=k := by decide
  have hblocks : blocks packet = univ.image (fun q : Fin 7 × Fin 5 => P q.1 q.2) := by
    ext B
    constructor
    · intro h
      obtain ⟨q,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨(q.1,2*q.2),mem_univ _,equal q.1 q.2⟩
    · intro h
      obtain ⟨q,_,rfl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨(q.1,3*q.2),mem_univ _,?_⟩
      change block packet q.1 (3*q.2) = P q.1 q.2
      rw [← equal,back]
  have distance (x y : Fin 15) (hne : x ≠ y) :
      wordDistance (fun d => packet d x) (fun d => packet d y) = 9 := by
    apply (distance_nine_iff packet ib x y).2
    rw [hblocks]
    exact hPair x y hne
  refine ⟨fun x d => packet d x, ?_, equal, distance⟩
  intro x y same
  by_contra hne
  have contrad := distance x y hne
  change (fun d => packet d x) = (fun d => packet d y) at same
  rw [same] at contrad
  simp [wordDistance, symbolDistance] at contrad

end Design16.LeeEncoding

#print axioms Design16.LeeEncoding.physical_count_add_distance
#print axioms Design16.LeeEncoding.distance_nine_iff

#print axioms Design16.LeeEncoding.pentagon_encoding

#print axioms Design16.LeeEncoding.physical_pentagon_code



