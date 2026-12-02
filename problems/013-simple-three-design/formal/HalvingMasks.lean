import HalvingParity

namespace Design16.Halving
open Finset

abbrev Mask := Fin 65536

def decode (s : Finset Mask) : Family := s.image (fun m => ofMask m.val)

private theorem subsetMask (m n : Nat) (small : m < 65536) :
    ofMask m ⊆ ofMask n ↔ m &&& n = m := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 16
    · cases hm : m.testBit i
      · simp
      · have hx : (⟨i,hi⟩ : Point) ∈ ofMask m := by simpa [ofMask] using hm
        have hy : n.testBit i = true := by simpa [ofMask] using h hx
        simp [hy]
    · have hm : m.testBit i = false := Nat.testBit_lt_two_pow (small.trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ i)))
      simp [hm]
  · intro h i hi
    have hm : m.testBit i.val = true := by simpa [ofMask] using hi
    have hx := congrArg (fun x : Nat => x.testBit i.val) h
    rw [Nat.testBit_and,hm] at hx
    simpa [ofMask] using hx

theorem subsetMask_iff (m n : Nat) (small : m < 65536) :
    ofMask m ⊆ ofMask n ↔ m &&& n = m := subsetMask m n small

theorem ofMask_inj : Function.Injective (fun m : Mask => ofMask m.val) := by
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16
  · simpa [ofMask] using (congrArg (fun B : Block => decide ((⟨i,hi⟩ : Point) ∈ B)) h)
  · have bound : 65536 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ i)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le bound),Nat.testBit_lt_two_pow (b.isLt.trans_le bound)]

def countMasks (s : Finset Mask) (n : Nat) : Nat :=
  (s.filter (fun m => m.val &&& n = m.val)).card

theorem countMasks_spec (s : Finset Mask) (n : Nat) :
    countWithin (decode s) (ofMask n) = countMasks s n := by
  unfold countWithin countMasks decode
  have e : (s.image fun m : Mask => ofMask m.val).filter (fun b => b ⊆ ofMask n) =
      (s.filter (fun m => m.val &&& n = m.val)).image (fun m => ofMask m.val) := by
    ext block
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨m,hm,rfl⟩,hb⟩
      exact ⟨m,⟨hm,(subsetMask _ _ m.isLt).mp hb⟩,rfl⟩
    · rintro ⟨m,⟨hm,hb⟩,rfl⟩
      exact ⟨⟨m,hm,rfl⟩,(subsetMask _ _ m.isLt).mpr hb⟩
  rw [e,card_image_of_injective _ ofMask_inj]

def packPoints (points : List Point) : Nat := points.foldr (fun p acc => (2^p.val) ||| acc) 0

theorem bitPackPoints (points : List Point) (p : Point) :
    (packPoints points).testBit p.val = decide (p ∈ points) := by
  induction points with
  | nil => simp [packPoints]
  | cons x xs ih =>
    simp only [packPoints,List.foldr_cons,Nat.testBit_or,Nat.testBit_two_pow,List.mem_cons]
    change (decide (x.val = p.val) || (packPoints xs).testBit p.val) = decide (p = x ∨ p ∈ xs)
    have he : (x.val = p.val) ↔ p = x := ⟨fun h => (Fin.ext h).symm,fun h => congrArg Fin.val h.symm⟩
    rw [ih]
    simp [he]

def rawMove (jt : Fin 5 × Point) (m : Nat) : Nat :=
  packPoints (((List.finRange 16).filter (fun p => m.testBit p.val)).map (pointImage jt))

theorem rawMove_spec (jt : Fin 5 × Point) (m : Nat) :
    ofMask (rawMove jt m) = (ofMask m).image (pointImage jt) := by
  ext p
  simp [ofMask,rawMove,bitPackPoints]

theorem rawHostParity (w : Finset Mask) (m n : Nat)
    (first : ∀ jt : Fin 5 × Point, countMasks w (rawMove jt m) % 2 = 0)
    (second : ∀ jt : Fin 5 × Point, countMasks w (rawMove jt n) % 2 = 0) :
    ∀ b ∈ hostOf m n, countWithin (decode w) b % 2 = 0 := by
  have fromOrbit (k : Nat) (hk : ∀ jt : Fin 5 × Point, countMasks w (rawMove jt k) % 2 = 0) :
      ∀ b ∈ orbit (ofMask k), countWithin (decode w) b % 2 = 0 := by
    intro b hb
    obtain ⟨jt,_,rfl⟩ := mem_image.mp hb
    rw [← rawMove_spec, countMasks_spec]
    exact hk jt
  intro b hb
  rcases mem_union.mp hb with h | h
  · exact fromOrbit m first b h
  · exact fromOrbit n second b h

def moveIndex (jt : Fin 5 × Point) : Nat := jt.1.val * 16 + jt.2.val

def moveAt (table : List Nat) (jt : Fin 5 × Point) : Nat := table[moveIndex jt]!

def listCount (w : List Mask) (n : Nat) : Nat :=
  (w.filter (fun m => m.val &&& n == m.val)).length

theorem listCount_spec (w : List Mask) (nd : w.Nodup) (n : Nat) :
    countMasks w.toFinset n = listCount w n := by
  have h : w.toFinset.filter (fun m => m.val &&& n = m.val) =
      (w.filter (fun m => m.val &&& n == m.val)).toFinset := by
    ext m
    simp
  unfold countMasks listCount
  rw [h,List.toFinset_card_of_nodup (nd.filter _)]

theorem decodedTriples (w : List Mask)
    (check : w.all (fun m => decide ((ofMask m.val).card = 3)) = true) :
    ∀ t ∈ decode w.toFinset, t.card = 3 := by
  intro t ht
  obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
  exact of_decide_eq_true (List.all_eq_true.mp check _ (List.mem_toFinset.mp hm))

theorem decodedSize (w : List Mask) (nd : w.Nodup) : (decode w.toFinset).card = w.length := by
  rw [decode,card_image_of_injective _ ofMask_inj,List.toFinset_card_of_nodup nd]

theorem certifiedOrbitParity (w : List Mask) (nd : w.Nodup) (m : Nat) (table : List Nat)
    (length : table.length = 80)
    (row : ∀ jt : Fin 5 × Point, rawMove jt m = moveAt table jt)
    (check : table.all (fun b => decide (listCount w b % 2 = 0)) = true) :
    ∀ jt : Fin 5 × Point, countMasks w.toFinset (rawMove jt m) % 2 = 0 := by
  intro jt
  have hi : moveIndex jt < table.length := by
    unfold moveIndex
    have h₁ := jt.1.isLt
    have h₂ := jt.2.isLt
    omega
  have hm : moveAt table jt ∈ table := by
    rw [moveAt, getElem!_pos table _ hi]
    exact List.getElem_mem (l := table) hi
  rw [row jt, listCount_spec w nd]
  exact of_decide_eq_true (List.all_eq_true.mp check _ hm)

end Design16.Halving
