import GradedNumeric

namespace CoverForty.TwentySample
open GradedPrice

/-- The bit counts of values 0 through 15 packed into sixteen three-bit fields. -/
private def nibbleRank (n : ℕ) : ℕ :=
  (155746543670344 >>> (3 * n)) % 8

/-- The four chunks use fifteen bits in total, matching the block coordinates. -/
def fastRank (m : ℕ) : ℕ :=
  nibbleRank (m % 16) + nibbleRank ((m >>> 4) % 16) +
    nibbleRank ((m >>> 8) % 16) + nibbleRank ((m >>> 12) % 8)

private theorem nibbleRank_eq (n : ℕ) (small : n < 16) :
    nibbleRank n =
      (n.testBit 0).toNat + (n.testBit 1).toNat +
        (n.testBit 2).toNat + (n.testBit 3).toNat :=
  (by decide +kernel : ∀ i : Fin 16, nibbleRank i.val =
    (i.val.testBit 0).toNat + (i.val.testBit 1).toNat +
      (i.val.testBit 2).toNat + (i.val.testBit 3).toNat) ⟨n,small⟩

private theorem chunkRank (m shift : ℕ) :
    nibbleRank ((m >>> shift) % 16) =
      (m.testBit shift).toNat + (m.testBit (shift+1)).toNat +
        (m.testBit (shift+2)).toNat + (m.testBit (shift+3)).toNat := by
  rw [nibbleRank_eq _ (Nat.mod_lt _ (by decide))]
  have chunkBit (i : ℕ) (hi : i < 4) :
      ((m >>> shift) % 16).testBit i = m.testBit (shift+i) := by
    change ((m >>> shift) % 2^4).testBit i = _
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hi,decide_true,Bool.true_and]
  rw [chunkBit 0 (by decide),chunkBit 1 (by decide),chunkBit 2 (by decide),chunkBit 3 (by decide),Nat.add_zero]

theorem fastRank_eq (m : ℕ) : fastRank m = maskRank m := by
  unfold fastRank
  have low := chunkRank m 0
  rw [Nat.shiftRight_zero] at low
  rw [low,chunkRank m 4,chunkRank m 8]
  rw [nibbleRank_eq _ (show ((m >>> 12) % 8) < 16 from
    (Nat.mod_lt _ (by decide)).trans (by decide))]
  have top (i : ℕ) : ((m >>> 12) % 8).testBit i =
      (decide (i < 3) && m.testBit (12 + i)) := by
    change ((m >>> 12) % 2^3).testBit i = _
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp only [top]
  unfold maskRank
  rw [show List.finRange 15 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] by decide +kernel]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bitUse]
  change _ = (m.testBit 0).toNat + ((m.testBit 1).toNat + ((m.testBit 2).toNat +
    ((m.testBit 3).toNat + ((m.testBit 4).toNat + ((m.testBit 5).toNat +
    ((m.testBit 6).toNat + ((m.testBit 7).toNat + ((m.testBit 8).toNat +
    ((m.testBit 9).toNat + ((m.testBit 10).toNat + ((m.testBit 11).toNat +
    ((m.testBit 12).toNat + ((m.testBit 13).toNat + ((m.testBit 14).toNat + 0))))))))))))))
  simp only [Nat.reduceAdd,Nat.reduceLT,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.toNat_false]
  omega

#print axioms fastRank_eq
end CoverForty.TwentySample
