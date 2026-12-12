import Reps019

open Finset Prime019

namespace Reps019

def counts : List (ℕ × ℕ) :=
  [(29, 4), (31, 1), (37, 2), (41, 6), (43, 4), (47, 3),
   (53, 8), (59, 6), (61, 5), (67, 5)]

private theorem checkedPrimes :
    ((List.range' 29 39).filter (fun p => decide p.Prime)) = counts.map Prod.fst := by
  decide +kernel

theorem mem_counts {p : ℕ} (hprime : p.Prime) (hp : 29 ≤ p) (hp' : p ≤ 67) :
    ∃ n, (p, n) ∈ counts := by
  have hpMem : p ∈ (List.range' 29 39).filter (fun q => decide q.Prime) :=
    List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega), decide_eq_true hprime⟩
  rw [checkedPrimes] at hpMem
  obtain ⟨⟨_, n⟩, hn, rfl⟩ := List.mem_map.mp hpMem
  exact ⟨n, hn⟩

/-- A consecutive pair of labels determines the scalar by subtracting the two images. -/
private def anchor (xs : List ℕ) : ℕ :=
  if xs.contains 1 then 0 else if xs.contains 3 then 2 else 5

private abbrev repData (p : ℕ) (xs : List ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, x < p) ∧
  (pointSet p xs).card = 6 ∧
  (∀ a ∈ pointSet p xs, ∀ b ∈ pointSet p xs, ∀ c ∈ pointSet p xs,
    a + c = 2 * b → a = b) ∧
  (reflections (pointSet p xs)).card = score p ∧ anchor xs ∈ xs ∧ anchor xs + 1 ∈ xs

private def repDataDecision (p : ℕ) (xs : List ℕ) [NeZero p] :
    Decidable (repData p xs) := inferInstance

private def checkData (p : ℕ) : Bool :=
  if hp : 0 < p then
    letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
    (reps p).all fun xs => @decide _ (repDataDecision p xs)
  else false

private theorem checkedCounts : counts.all (fun row =>
    decide ((reps row.1).Nodup ∧ (reps row.1).length = row.2 ∧ 0 < row.2)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedData : counts.all (fun row => checkData row.1) = true := by
  decide +kernel

private theorem data_of_row {p n : ℕ} (hn : (p, n) ∈ counts) (hp : 0 < p)
    {xs : List ℕ} (hx : xs ∈ reps p) : repData p xs := by
  have h := List.all_eq_true.mp checkedData (p, n) hn
  simp only [checkData, dite_eq_left hp] at h
  exact @of_decide_eq_true _ (@repDataDecision p xs ⟨Nat.ne_of_gt hp⟩) (List.all_eq_true.mp h xs hx)

theorem reps_nodup_and_count {p n : ℕ} (hn : (p, n) ∈ counts) :
    (reps p).Nodup ∧ (reps p).length = n :=
  let h := of_decide_eq_true (List.all_eq_true.mp checkedCounts (p, n) hn)
  ⟨h.1, h.2.1⟩

theorem reps_exists {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) (hp' : p ≤ 67) :
    ∃ xs, xs ∈ reps p := by
  obtain ⟨n, hn⟩ := mem_counts Fact.out hp hp'
  have h := of_decide_eq_true (List.all_eq_true.mp checkedCounts (p, n) hn)
  have hpos : 0 < (reps p).length := h.2.1.symm ▸ h.2.2
  cases heq : reps p with
  | nil => simp [heq] at hpos
  | cons xs ys => exact ⟨xs, by simp⟩

theorem reps_normalized {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) (hp' : p ≤ 67)
    {xs : List ℕ} (hx : xs ∈ reps p) : xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, x < p := by
  obtain ⟨n, hn⟩ := mem_counts Fact.out hp hp'
  have h := data_of_row hn (by omega) hx
  exact ⟨h.1, h.2.1⟩

theorem reps_spec {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) (hp' : p ≤ 67)
    {xs : List ℕ} (hx : xs ∈ reps p) :
    (pointSet p xs).card = 6 ∧ ProgressionFree (pointSet p xs) ∧
      (reflections (pointSet p xs)).card = score p := by
  obtain ⟨n, hn⟩ := mem_counts Fact.out hp hp'
  have h := data_of_row hn (by omega) hx
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem affine_reps_spec {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) (hp' : p ≤ 67)
    {xs : List ℕ} (hx : xs ∈ reps p) {A : Finset (ZMod p)}
    (hA : HasAffineShape A (pointSet p xs)) :
    A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = score p := by
  obtain ⟨t, d, hd, rfl⟩ := hA
  obtain ⟨hc, hf, hr⟩ := reps_spec hp hp' hx
  rw [card_image_of_injective _ (affine_inj t hd), reflections_image,
    card_image_of_injective _ (affine_inj t hd)]
  exact ⟨hc, free_image hd hf, hr⟩

private def mapped (p a u v x : ℕ) : ℕ :=
  (u + (v + p - u) * (x + p - a)) % p

private def rejected (p : ℕ) (xs ys : List ℕ) : Bool :=
  ys.all fun u => ys.all fun v =>
    if u = v then true else
      xs.any fun x => decide (mapped p (anchor xs) u v x ∉ ys)

private theorem rejected_sound {p : ℕ} [Fact p.Prime] {xs ys : List ℕ}
    (ha : anchor xs ∈ xs) (ha' : anchor xs + 1 ∈ xs)
    (hxs : ∀ x ∈ xs, x < p) (hys : ∀ y ∈ ys, y < p)
    (h : rejected p xs ys = true) :
    ¬ HasAffineShape (pointSet p ys) (pointSet p xs) := by
  rintro ⟨t, d, hd, heq⟩
  have himage (x : ℕ) (hx : x ∈ xs) :
      affine t d (x : ZMod p) ∈ pointSet p ys := by
    rw [heq]
    exact Finset.mem_image_of_mem _ (mem_pointSet.mpr ⟨x, hx, rfl⟩)
  obtain ⟨u, hu, hU⟩ := mem_pointSet.mp (himage _ ha)
  obtain ⟨v, hv, hV⟩ := mem_pointSet.mp (himage _ ha')
  simp only [affine, Nat.cast_add, Nat.cast_one] at hU hV
  have hd' : (v : ZMod p) - (u : ZMod p) = d := by
    linear_combination hV - hU
  have huv : u ≠ v := by
    intro he
    subst v
    exact hd (by simpa using hd'.symm)
  unfold rejected at h
  have hbad := List.all_eq_true.mp (List.all_eq_true.mp h u hu) v hv
  simp only [ite_eq_right huv, List.any_eq_true, decide_eq_true_eq] at hbad
  obtain ⟨x, hx, hbad⟩ := hbad
  have hUle : u ≤ v + p := by have := hys u hu; omega
  have hAle : anchor xs ≤ x + p := by have := hxs _ ha; omega
  have hcast : (mapped p (anchor xs) u v x : ZMod p) = affine t d (x : ZMod p) := by
    simp only [mapped, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hUle,
      Nat.cast_sub hAle, ZMod.natCast_self, add_zero, hd', affine]
    linear_combination hU
  obtain ⟨w, hw, hwcast⟩ := mem_pointSet.mp (himage x hx)
  have hm : mapped p (anchor xs) u v x = w :=
    cast_inj_of_lt (Nat.mod_lt _ (NeZero.pos p)) (hys w hw) (hcast.trans hwcast.symm)
  exact hbad (hm.symm ▸ hw)
private def checkPairs (p : ℕ) : Bool :=
  (reps p).all fun xs => (reps p).all fun ys =>
    if xs = ys then true else rejected p xs ys

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem checkedPairs : counts.all (fun row => checkPairs row.1) = true := by
  decide +kernel

theorem reps_eq_of_affine {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) (hp' : p ≤ 67)
    {xs ys : List ℕ} (hx : xs ∈ reps p) (hy : ys ∈ reps p)
    (hshape : HasAffineShape (pointSet p ys) (pointSet p xs)) : xs = ys := by
  by_contra hne
  obtain ⟨n, hn⟩ := mem_counts Fact.out hp hp'
  have hpairs := List.all_eq_true.mp checkedPairs (p, n) hn
  have h := List.all_eq_true.mp (List.all_eq_true.mp hpairs xs hx) ys hy
  simp only [ite_eq_right hne] at h
  have hdata := data_of_row hn (by omega) hx
  have hydata := data_of_row hn (by omega) hy
  exact rejected_sound hdata.2.2.2.2.2.1 hdata.2.2.2.2.2.2 hdata.2.1 hydata.2.1 h hshape

theorem reps_eq_of_common_shape {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) (hp' : p ≤ 67)
    {xs ys : List ℕ} (hx : xs ∈ reps p) (hy : ys ∈ reps p) {A : Finset (ZMod p)}
    (hxs : HasAffineShape A (pointSet p xs)) (hys : HasAffineShape A (pointSet p ys)) :
    xs = ys :=
  reps_eq_of_affine hp hp' hx hy (shape_trans (shape_symm hys) hxs)

#print axioms mem_counts
#print axioms reps_nodup_and_count
#print axioms reps_exists
#print axioms reps_normalized
#print axioms reps_spec
#print axioms affine_reps_spec
#print axioms reps_eq_of_affine
#print axioms reps_eq_of_common_shape

end Reps019



