import ResidueScan

open Finset Prime019 Packed019

namespace Scan019

theorem maps_sound {p : ℕ} [Fact p.Prime] {sources : List (List ℕ)} {xs : List ℕ}
    {key : ℕ} (h : maps p sources xs key = true) :
    ∃ ys ∈ sources, HasAffineShape (pointSet p xs) (pointSet p ys) := by
  cases source : sources[key / p / p]? with
  | none => simp [maps, source] at h
  | some ys =>
    simp only [maps, source, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    let d := key % p
    let t := (key / p) % p
    let f (x : ℕ) := (t + d * x) % p
    have cast_f (x : ℕ) : (f x : ZMod p) = affine (t : ZMod p) (d : ZMod p) (x : ZMod p) := by
      simp [f, affine, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    have mem_equiv (n : ℕ) : n ∈ ys.map f ↔ n ∈ xs := by
      rw [← contains_iff (ys.map f) n, ← contains_iff xs n]
      change pack (ys.map (fun x => ((key / p) % p + key % p * x) % p)) / mark n % 2 = 1 ↔ _
      rw [h.2]
    have hd : (d : ZMod p) ≠ 0 := by
      intro hd0
      have hp : 0 < p := (Fact.out : p.Prime).pos
      exact h.1 (cast_inj_of_lt (Nat.mod_lt _ hp) hp (hd0.trans (Nat.cast_zero).symm))
    refine ⟨ys, List.mem_of_getElem? source, (t : ZMod p), (d : ZMod p), hd, ?_⟩
    ext z
    simp only [mem_image, mem_pointSet]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ((mem_equiv n).mpr hn)
      exact ⟨(a : ZMod p), ⟨a, ha, rfl⟩, (cast_f a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨f a, (mem_equiv _).mp (List.mem_map.mpr ⟨a, ha, rfl⟩), cast_f a⟩

private theorem pointSet_cons (p z : ℕ) (xs : List ℕ) :
    pointSet p (z :: xs) = insert (z : ZMod p) (pointSet p xs) := by
  ext w
  simp only [mem_pointSet, List.mem_cons, mem_insert]
  constructor
  · rintro ⟨x, rfl | hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨z, Or.inl rfl, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

private theorem values_insert {p z : ℕ} {xs : List ℕ} (hz : z < p) :
    (values p (z :: xs)).toFinset = (values p xs ++ extra p z xs).toFinset := by
  have hdiag : residue p z z = z := by
    unfold residue
    rw [show 2 * z + p - z = z + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
  ext w
  simp only [List.mem_toFinset, values, List.mem_flatMap, List.mem_map, List.mem_append,
    extra, List.mem_cons]
  constructor
  · rintro ⟨a, rfl | ha, b, rfl | hb, rfl⟩
    · exact Or.inr (Or.inl hdiag)
    · exact Or.inr (Or.inr (Or.inl ⟨b, hb, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩))
    · exact Or.inl ⟨a, ha, b, hb, rfl⟩
  · rintro (⟨a, ha, b, hb, rfl⟩ | rfl | ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, Or.inr ha, b, Or.inr hb, rfl⟩
    · exact ⟨_, Or.inl rfl, _, Or.inl rfl, hdiag⟩
    · exact ⟨z, Or.inl rfl, b, Or.inr hb, rfl⟩
    · exact ⟨a, Or.inr ha, z, Or.inl rfl, rfl⟩

theorem extend_sound {p : ℕ} [Fact p.Prime] {row : Row} (hit : extend p row = true)
    {z : ZMod p} (hz : z ∉ pointSet p row.1)
    (hf : ProgressionFree (insert z (pointSet p row.1)))
    (hs : (reflections (insert z (pointSet p row.1))).card ≤ Reps019.score p) :
    ∃ ys ∈ Reps019.reps p, HasAffineShape (insert z (pointSet p row.1)) (pointSet p ys) := by
  simp only [extend, Bool.and_eq_true] at hit
  let w := z.val
  have hwp : w < p := z.val_lt
  have hwz : (w : ZMod p) = z := ZMod.natCast_zmod_val z
  have hcheck := List.all_eq_true.mp hit.2 w (List.mem_range.mpr hwp)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  have hbound (a : ℕ) (ha : a ∈ row.1) : a < p := by
    simpa only [decide_eq_true_eq] using (List.all_eq_true.mp hit.1 a ha)
  have hbounded (a : ℕ) (ha : a ∈ w :: row.1) : a < p := by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hwp
    · exact hbound a ha
  have hins : pointSet p (w :: row.1) = insert z (pointSet p row.1) := by
    rw [pointSet_cons, hwz]
  rcases hcheck with ((hreflect | hscore) | hbad) | hmap
  · exfalso
    have hwmem := (contains_iff (values p row.1) w).mp hreflect
    simp only [values, List.mem_flatMap, List.mem_map] at hwmem
    obtain ⟨a, ha, b, hb, hab⟩ := hwmem
    have hwref : (w : ZMod p) = 2 * (a : ZMod p) - (b : ZMod p) := by
      rw [← hab]
      exact cast_residue (hbound b hb)
    have hamem : (a : ZMod p) ∈ pointSet p row.1 := mem_pointSet.mpr ⟨a, ha, rfl⟩
    have hbmem : (b : ZMod p) ∈ pointSet p row.1 := mem_pointSet.mpr ⟨b, hb, rfl⟩
    have hsum : (b : ZMod p) + z = 2 * (a : ZMod p) := by
      rw [← hwz, hwref]
      ring
    have hba := hf _ (mem_insert_of_mem hbmem) _ (mem_insert_of_mem hamem) _
      (mem_insert_self _ _) hsum
    have haz : (a : ZMod p) = z := by
      rw [← hwz, hwref, hba]
      ring
    exact hz (haz ▸ hamem)
  · exfalso
    have hmod : (pack (values p row.1) ||| pack (extra p w row.1)) % 63 =
        (reflections (insert z (pointSet p row.1))).card % 63 := by
      rw [← pack_append, pack_mod, ← values_insert hwp, ← valueCount,
        ← count_reflections hbounded, hins]
    rw [hmod] at hscore
    exact (not_lt_of_ge ((Nat.mod_le _ _).trans hs)) hscore
  · exact (Bool.false_ne_true ((not_badAP hbounded (hins ▸ hf)).symm.trans hbad)).elim
  · obtain ⟨ys, hy, hshape⟩ := maps_sound hmap
    exact ⟨ys, hy, hins ▸ hshape⟩

#print axioms maps_sound
#print axioms extend_sound

end Scan019
