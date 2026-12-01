import TripleDeck

namespace Design13.Cyclic
open TripleDeck

def orbit (b : Nat) : List Nat := (List.range 13).map (translate b)
def developed (starters : List Nat) : List Nat := starters.flatMap orbit
def count (blocks : List Nat) (r : Nat) : Nat := blocks.countP (fun b => r &&& b == r)
def cell (b r : Nat) : Nat := count (orbit b) r
def rows := representatives 4
def triples := representatives 3
def total (rs : List Nat) (f : Nat → Nat) : Nat := (rs.map f).sum

theorem total_cons (r : Nat) (rs : List Nat) (f : Nat → Nat) :
    total (r::rs) f = f r + total rs f := rfl
theorem total_add (rs : List Nat) (f g : Nat → Nat) :
    total rs (fun r => f r + g r) = total rs f + total rs g := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [total_cons, ih]; omega
theorem total_congr {rs : List Nat} {f g : Nat → Nat} (h : ∀ r ∈ rs, f r = g r) :
    total rs f = total rs g := by
  unfold total
  rw [List.map_congr_left h]

theorem count_cons (b : Nat) (ss : List Nat) (r : Nat) :
    count (developed (b::ss)) r = cell b r + count (developed ss) r := by
  simp [developed, List.flatMap_cons, count, cell, List.countP_append]

-- Index checks on the three physical layers. There are 15 four-subsets of a
-- six-set. A triple in such a six-set has three four-subset extensions.
def colFacts (b : Nat) : Bool :=
  total rows (cell b) == 15 && triples.all (fun t =>
    total rows (fun r => cell r t * cell b r) == 3 * cell b t)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem finite_columns : (representatives 6).all colFacts = true := by decide +kernel

theorem column_sum {b : Nat} (hb : b ∈ representatives 6) : total rows (cell b) = 15 := by
  have h := List.all_eq_true.mp finite_columns b hb
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

theorem column_triple {b t : Nat} (hb : b ∈ representatives 6) (ht : t ∈ triples) :
    total rows (fun r => cell r t * cell b r) = 3 * cell b t := by
  have h := List.all_eq_true.mp finite_columns b hb
  exact beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 t ht)

theorem developed_sum (ss : List Nat) (h : ∀ b ∈ ss, b ∈ representatives 6) :
    total rows (count (developed ss)) = 15 * ss.length := by
  induction ss with
  | nil => decide +kernel
  | cons b ss ih =>
    have hb := h b (by simp)
    have hs := ih (fun c hc => h c (by simp [hc]))
    have he := total_congr (rs := rows) (fun r _ => count_cons b ss r)
    rw [he, total_add, column_sum hb, hs, List.length_cons]
    omega

theorem developed_triple (ss : List Nat) (h : ∀ b ∈ ss, b ∈ representatives 6)
    {t : Nat} (ht : t ∈ triples) :
    total rows (fun r => cell r t * count (developed ss) r) = 3 * count (developed ss) t := by
  induction ss with
  | nil =>
    have hx : total rows (fun r => cell r t * count (developed []) r) = 0 := by
      simp [total, count, developed]
      decide +kernel
    simpa [count, developed] using hx
  | cons b ss ih =>
    have hb := h b (by simp)
    have hs := ih (fun c hc => h c (by simp [hc]))
    have he := total_congr (rs := rows) (fun r _ => congrArg (cell r t * ·) (count_cons b ss r))
    rw [he]
    simp only [Nat.mul_add, total_add, column_triple hb ht, hs, count_cons]

theorem row_count : rows.length = 55 := by decide +kernel
end Design13.Cyclic
