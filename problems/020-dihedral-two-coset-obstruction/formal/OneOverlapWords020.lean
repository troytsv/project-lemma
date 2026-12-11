import OneOverlapRadix020
import Mathlib.Tactic

open scoped BigOperators

namespace OneOverlap020.Words

def words (bound : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], r, val => if r == 0 then [val] else []
  | w :: ws, r, val => (List.range (min bound r + 1)).flatMap fun i =>
      words bound ws (r-i) (val+i*w)

def pairWeight (p i : ℕ) : ℕ := (p+1)^i+(p+1)^(p-i)

def indices (h : ℕ) : List ℕ := List.range' 1 h

/-- Every bounded list of coefficients occurs in the list of exact-total words. -/
theorem mem_words_of_coeffs (W a : ℕ → ℕ) (idx : List ℕ) (cap seed : ℕ)
    (hbound : ∀ i ∈ idx, a i ≤ cap) :
    seed + (idx.map fun i ↦ a i * W i).sum ∈
      words cap (idx.map W) (idx.map a).sum seed := by
  induction idx generalizing seed with
  | nil => simp [words]
  | cons i rest ih =>
    simp only [List.map_cons, List.sum_cons, words, List.mem_flatMap, List.mem_range]
    refine ⟨a i, ?_, ?_⟩
    · have hi := hbound i List.mem_cons_self
      omega
    · have hrest := ih (seed + a i * W i) (fun k hk ↦ hbound k (List.mem_cons_of_mem i hk))
      rw [Nat.add_sub_cancel_left]
      simpa only [Nat.add_assoc] using hrest

private theorem sum_range_list (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]

private theorem sum_indices (h : ℕ) (f : ℕ → ℕ) :
    ((indices h).map f).sum = ∑ i ∈ Finset.range h, f (i+1) := by
  unfold indices
  rw [List.range'_eq_map_range, List.map_map]
  simpa [Function.comp_def, Nat.add_comm] using sum_range_list h (fun i ↦ f (i+1))

variable {p : ℕ} [NeZero p]

private theorem sum_zmod_range (F : ℕ → ℕ) (a : ZMod p → ℕ) :
    (∑ i : ZMod p, a i * F i.val) = ∑ i ∈ Finset.range p, a (i : ZMod p) * F i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun i => by
    change a (i.val : ZMod p) * F i.val = a (ZMod.finEquiv p i) * F (ZMod.finEquiv p i).val
    have hv : (i.val : ZMod p) = ZMod.finEquiv p i := by
      simpa only [Radix.finEquiv_val] using ZMod.natCast_zmod_val (ZMod.finEquiv p i)
    calc
      _ = a (ZMod.finEquiv p i) * F i.val := by rw [hv]
      _ = _ := by rw [Radix.finEquiv_val]).symm

private theorem sum_paired (h : ℕ) (hp : p = 2*h+1) (a : ZMod p → ℕ)
    (hs : ∀ j, a (-j) = a j) (F : ℕ → ℕ) :
    (∑ i : ZMod p, a i * F i.val) =
      a 0 * F 0 + ((indices h).map fun i : ℕ ↦ a (i : ZMod p) * (F i + F (p-i))).sum := by
  rw [sum_zmod_range, sum_indices]
  let g : ℕ → ℕ := fun i ↦ a (i : ZMod p) * F i
  change (∑ i ∈ Finset.range p, g i) = a 0 * F 0 +
    ∑ i ∈ Finset.range h, a ((i+1 : ℕ) : ZMod p) * (F (i+1) + F (p-(i+1)))
  have hsize : p = h+h+1 := by omega
  have hsplit :
      (∑ i ∈ Finset.range p, g i) =
        g 0 + (∑ i ∈ Finset.range h, g (i+1)) + ∑ i ∈ Finset.range h, g (h+i+1) := by
    rw [hsize, Finset.sum_range_succ', Finset.sum_range_add]
    ac_rfl
  have hg0 : g 0 = a 0 * F 0 := by simp [g]
  rw [hsplit, ← hg0]
  have hreflect :
      (∑ i ∈ Finset.range h, g (h+i+1)) = ∑ i ∈ Finset.range h, g (p-(i+1)) := by
    rw [← Finset.sum_range_reflect (fun i ↦ g (h+i+1))]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    congr 1
    omega
  rw [hreflect, Nat.add_assoc, ← Finset.sum_add_distrib]
  apply congrArg (g 0 + ·)
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hx : ((p-(i+1) : ℕ) : ZMod p) = -((i+1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  change a (↑(i+1 : ℕ)) * F (i+1) + a (↑(p-(i+1) : ℕ)) * F (p-(i+1)) =
    a (↑(i+1 : ℕ)) * (F (i+1) + F (p-(i+1)))
  rw [hx, hs, Nat.mul_add]

def pairDegrees (a : ZMod p → ℕ) (h : ℕ) : ℕ :=
  ((indices h).map fun i : ℕ ↦ a (i : ZMod p)).sum

theorem encode_eq_centered_word (a : ZMod p → ℕ) (h : ℕ) (hp : p = 2*h+1)
    (hs : ∀ j, a (-j) = a j) :
    Radix.encode a = a 0 + ((indices h).map fun i : ℕ ↦ a (i : ZMod p) * pairWeight p i).sum := by
  simpa [Radix.encode, pairWeight] using sum_paired h hp a hs (fun i ↦ (p+1)^i)

theorem pair_mass_eq (a : ZMod p → ℕ) (h : ℕ) (hp : p = 2*h+1)
    (hs : ∀ j, a (-j) = a j) :
    (∑ i : ZMod p, a i) = a 0 + 2 * pairDegrees a h := by
  simpa [pairDegrees, Nat.mul_comm, List.sum_map_mul_right] using sum_paired h hp a hs (fun _ ↦ 1)

theorem center_mod_two (a : ZMod p → ℕ) (h size : ℕ) (hp : p = 2*h+1)
    (hs : ∀ j, a (-j) = a j) (hm : ∑ i : ZMod p, a i = size) :
    a 0 % 2 = size % 2 := by
  have hh := pair_mass_eq a h hp hs
  omega

/-- A branch fixes the total of the nonzero half-profile and its first coefficient.
The remaining coefficients occupy rows 2 through h in ascending order. -/
def branchWords (p h size pairs cap : ℕ) : List ℕ :=
  words cap ((List.range' 2 (h-1)).map (pairWeight p)) (pairs-cap)
    (size-2*pairs+cap*pairWeight p 1)

def normalizedWords (p h size : ℕ) : List ℕ :=
  (List.range (size/2+1)).flatMap fun pairs ↦
    (List.range (pairs+1)).flatMap fun cap ↦ branchWords p h size pairs cap

/-- Any chosen prefix of the centered half-profile leaves the encoding in the
bounded-composition word list for its remaining coefficients. -/
theorem normalized_encode_mem_after_prefix (a : ZMod p → ℕ) (h k : ℕ)
    (hp : p = 2*h+1) (hk : k ≤ h) (hs : ∀ j, a (-j) = a j)
    (hmax : ∀ j : ZMod p, j ≠ 0 → a j ≤ a 1) :
    let used := List.range' 1 k
    let rem := List.range' (k+1) (h-k)
    Radix.encode a ∈ words (a 1) (rem.map (pairWeight p))
      (pairDegrees a h - (used.map (fun i : ℕ ↦ a (i : ZMod p))).sum)
      (a 0 + (used.map fun i : ℕ ↦ a (i : ZMod p) * pairWeight p i).sum) := by
  dsimp only
  let used := List.range' 1 k
  let rem := List.range' (k+1) (h-k)
  let coeff (i : ℕ) := a (i : ZMod p)
  change Radix.encode a ∈ words (a 1) (rem.map (pairWeight p))
    (pairDegrees a h - (used.map coeff).sum)
    (a 0 + (used.map fun i ↦ coeff i * pairWeight p i).sum)
  have hsplit : indices h = used ++ rem := by
    have he : h = k + (h-k) := by omega
    change List.range' 1 h = List.range' 1 k ++ List.range' (k+1) (h-k)
    rw [Nat.add_comm k 1, List.range'_append_1, ← he]
  have hsum : pairDegrees a h = (used.map coeff).sum + (rem.map coeff).sum := by
    simp [pairDegrees, hsplit, coeff]
  have hword : Radix.encode a = (a 0 + (used.map fun i ↦ coeff i * pairWeight p i).sum) +
      (rem.map fun i ↦ coeff i * pairWeight p i).sum := by
    rw [encode_eq_centered_word a h hp hs, hsplit, List.map_append, List.sum_append, Nat.add_assoc]
  rw [hsum, Nat.add_sub_cancel_left, hword]
  apply mem_words_of_coeffs
  intro i hi
  have hh := List.mem_range'_1.mp hi
  have hlt : i < p := by omega
  have hin : (i : ZMod p) ≠ 0 := by
    intro hz
    have hz' := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hz'
    omega
  exact hmax (i : ZMod p) hin

/-- Domain coverage for the first-row-normalized words, with the first-row
count recovered as the branch cap and center parity enforced by the mass. -/
theorem normalized_encode_mem_branch (a : ZMod p → ℕ) (h size : ℕ)
    (hp : p = 2*h+1) (hh : 0<h) (hs : ∀ j, a (-j) = a j)
    (hm : ∑ j : ZMod p, a j = size)
    (hmax : ∀ j : ZMod p, j ≠ 0 → a j ≤ a 1) :
    ∃ pairs cap, pairs ≤ size/2 ∧ cap ≤ pairs ∧ Radix.encode a ∈ branchWords p h size pairs cap := by
  let pairs := pairDegrees a h
  have hmass := pair_mass_eq a h hp hs
  change (∑ i : ZMod p, a i) = a 0 + 2*pairs at hmass
  rw [hm] at hmass
  have hcenter : size - 2*pairs = a 0 := by omega
  have hindex : indices h = 1 :: List.range' 2 (h-1) := by
    cases h with
    | zero => omega
    | succ h => rfl
  have hcap : a 1 ≤ pairs := by
    change a 1 ≤ pairDegrees a h
    rw [pairDegrees, hindex, List.map_cons, List.sum_cons, Nat.cast_one]
    omega
  refine ⟨pairs, a 1, by omega, hcap, ?_⟩
  have hprefix := normalized_encode_mem_after_prefix a h 1 hp hh hs hmax
  dsimp only at hprefix
  have hused : List.range' 1 1 = [1] := rfl
  rw [hused] at hprefix
  simpa only [branchWords, hcenter, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.cast_one] using hprefix

theorem normalized_encode_mem_words (a : ZMod p → ℕ) (h size : ℕ)
    (hp : p = 2*h+1) (hh : 0<h) (hs : ∀ j, a (-j) = a j)
    (hm : ∑ j : ZMod p, a j = size)
    (hmax : ∀ j : ZMod p, j ≠ 0 → a j ≤ a 1) :
    Radix.encode a ∈ normalizedWords p h size := by
  obtain ⟨pairs, cap, hpairs, hcap, hmem⟩ := normalized_encode_mem_branch a h size hp hh hs hm hmax
  simp only [normalizedWords, List.mem_flatMap, List.mem_range]
  exact ⟨pairs, by omega, cap, by omega, hmem⟩

#print axioms normalized_encode_mem_after_prefix
#print axioms normalized_encode_mem_branch
#print axioms normalized_encode_mem_words
#print axioms mem_words_of_coeffs
#print axioms encode_eq_centered_word
#print axioms pair_mass_eq

end OneOverlap020.Words
