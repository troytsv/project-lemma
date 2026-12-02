import HalvingRelabel

namespace Design16.Halving
open Finset

def renameMask (e : Equiv.Perm Point) (m : Mask) : Mask :=
  Fin.ofNat 65536 (packPoints (((List.finRange 16).filter (fun p => m.val.testBit p.val)).map e))

theorem renameMask_spec (e : Equiv.Perm Point) (m : Mask) :
    ofMask (renameMask e m).val = e.finsetCongr (ofMask m.val) := by
  ext p
  simp only [Equiv.finsetCongr_apply,map_eq_image,Equiv.toEmbedding_apply,ofMask,mem_filter,mem_univ,
    true_and,mem_image]
  change (packPoints (((List.finRange 16).filter (fun q : Point => m.val.testBit q.val)).map e) % 2^16).testBit p.val = true ↔ _
  rw [Nat.testBit_mod_two_pow]
  simp [bitPackPoints,p.isLt]

theorem relabel_decode (e : Equiv.Perm Point) (ls : List Mask) :
    relabel e (decode ls.toFinset) = decode (ls.map (renameMask e)).toFinset := by
  ext b
  simp only [relabel,decode,mem_map,mem_image,List.mem_toFinset,List.mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨_,⟨m,hm,rfl⟩,rfl⟩
    exact ⟨renameMask e m,⟨m,hm,rfl⟩, renameMask_spec _ _⟩
  · rintro ⟨_,⟨m,hm,rfl⟩,rfl⟩
    exact ⟨ofMask m.val,⟨m,hm,rfl⟩,(renameMask_spec _ _).symm⟩

theorem decode_append (a b : List Mask) :
    decode (a++b).toFinset = decode a.toFinset ∪ decode b.toFinset := by
  simp [decode,List.toFinset_append,image_union]

def equalMaskSets (a b : List Mask) : Bool := a.all b.contains && b.all a.contains

theorem sameDecode (a b : List Mask) (same : equalMaskSets a b = true) :
    decode a.toFinset = decode b.toFinset := by
  apply congrArg decode
  ext m
  simp only [List.mem_toFinset]
  obtain ⟨ab,ba⟩ : a.all b.contains = true ∧ b.all a.contains = true := by simpa [equalMaskSets] using same
  exact ⟨fun hm => List.contains_iff_mem.mp (List.all_eq_true.mp ab m hm),
    fun hm => List.contains_iff_mem.mp (List.all_eq_true.mp ba m hm)⟩

theorem sameHost {testsA testsB : List Mask} {a b c d : OrbitRow}
    (ha : ValidRow testsA a) (hb : ValidRow testsA b)
    (hc : ValidRow testsB c) (hd : ValidRow testsB d) (e : Equiv.Perm Point)
    (hs : equalMaskSets ((a.moved++b.moved).map (renameMask e)) (c.moved++d.moved) = true) :
    relabel e (hostOf a.seed.val b.seed.val) = hostOf c.seed.val d.seed.val := by
  change relabel e (rowOrbit a ∪ rowOrbit b) = rowOrbit c ∪ rowOrbit d
  rw [realizes ha,realizes hb,realizes hc,realizes hd,←decode_append,←decode_append,relabel_decode]
  exact sameDecode _ _ hs

def permAt (entries : List Point) (p : Point) := entries[p.val]!

def literalPerm (forward backward : List Point)
    (roundTrip : ∀ p, permAt backward (permAt forward p) = p ∧
      permAt forward (permAt backward p) = p) : Equiv.Perm Point :=
  ⟨permAt forward,permAt backward,fun p => (roundTrip p).1,fun p => (roundTrip p).2⟩

end Design16.Halving
