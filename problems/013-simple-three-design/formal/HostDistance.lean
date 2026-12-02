import HalvingRelabel

namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def bitsChee : List Mask := [11, 21, 25, 41, 67, 161, 259, 261, 529, 1033, 2051, 2177, 2561, 4101, 4129, 4161, 8257, 9217, 16513, 16641, 17409, 32801, 33025, 33281, 40961]
private def movesAChee : List Nat := [33341, 16702, 10439, 5323, 10451, 5347, 33404, 16828, 15746, 15937, 50984, 51988, 54056, 58132, 31874, 48193, 2731, 1367, 2734, 1373, 41146, 20597, 41194, 20693, 43786, 22277, 44554, 23813, 47776, 30032, 60064, 54608, 17803, 35399, 5422, 10781, 21688, 43124, 20962, 41681, 35653, 18314, 11797, 7466, 47188, 29864, 57937, 53666, 42307, 23171, 42268, 23084, 23092, 42296, 23233, 42434, 17317, 33626, 7333, 11354, 13402, 14501, 49498, 49829, 37221, 25242, 25749, 39018, 6486, 9897, 18009, 35238, 26001, 39522, 38244, 27288, 22041, 43302, 22854, 42633]
private def movesBChee : List Nat := [33847, 18491, 8653, 4814, 18547, 33971, 4828, 8684, 14212, 15176, 52513, 52754, 29512, 45956, 56338, 60449, 2921, 1942, 3734, 3433, 45206, 28777, 57449, 53398, 26891, 38407, 38414, 26893, 38576, 26992, 27104, 38608, 49295, 49231, 12335, 12319, 3320, 3316, 1010, 1009, 36800, 20416, 12080, 7984, 63500, 62476, 61955, 61699, 10019, 6931, 36236, 20044, 29234, 45361, 55496, 58564, 8999, 4891, 35981, 19534, 12914, 12721, 51416, 50404, 37321, 25286, 25654, 38969, 6556, 9836, 18019, 35219, 51601, 50786, 13924, 14744, 39961, 27686, 25414, 37769]

private theorem uniqueChee : bitsChee.Nodup := by decide +kernel
private theorem coversAChee : ∀ jt : Fin 5 × Point, rawMove jt 33341 = moveAt movesAChee jt := by
  decide +kernel
private theorem coversBChee : ∀ jt : Fin 5 × Point, rawMove jt 33847 = moveAt movesBChee jt := by
  decide +kernel
private theorem firstChee : ∀ jt : Fin 5 × Point, countMasks bitsChee.toFinset (rawMove jt 33341) % 2 = 0 :=
  certifiedOrbitParity bitsChee uniqueChee 33341 movesAChee (by decide) coversAChee (by decide +kernel)
private theorem secondChee : ∀ jt : Fin 5 × Point, countMasks bitsChee.toFinset (rawMove jt 33847) % 2 = 0 :=
  certifiedOrbitParity bitsChee uniqueChee 33847 movesBChee (by decide) coversBChee (by decide +kernel)

open Finset

private def H := hostOf 33341 33847

private theorem center_outside (D : Family) (hd : Index 5 D) :
    ∃ B ∈ D, (0 : Point) ∈ B ∧ B ∉ H := by
  classical
  let W := decode bitsChee.toFinset
  have central : ∀ t ∈ W, (0 : Point) ∈ t := by
    intro t ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    have e : bitsChee.all (fun n => n.val.testBit 0) = true := by decide +kernel
    simpa [ofMask] using List.all_eq_true.mp e m (List.mem_toFinset.mp hm)
  let allowed := H ∪ D.filter (fun B => (0 : Point) ∉ B)
  have forbidden := parity_obstruction allowed W (decodedTriples bitsChee (by decide +kernel))
    (by change (decode bitsChee.toFinset).card % 2 = 1
        rw [decodedSize bitsChee uniqueChee]; decide)
  have even : ∀ B ∈ allowed, countWithin W B % 2 = 0 := by
    intro B hb
    rcases mem_union.mp hb with h|h
    · exact rawHostParity bitsChee.toFinset 33341 33847 firstChee secondChee B h
    · have zero : W.filter (· ⊆ B) = ∅ := by
        rw [filter_eq_empty_iff]
        intro t ht sub; exact (mem_filter.mp h).2 (sub (central t ht))
      simp [countWithin,zero]
  by_contra! fail
  apply forbidden even D _ hd.2
  intro B hb
  by_cases h : (0:Point) ∈ B
  · exact mem_union_left _ (fail B hb h)
  · exact mem_union_right _ (mem_filter.mpr ⟨hb,h⟩)

private theorem twice : ∀ x y : Point, translate x (translate x y) = y := by decide +kernel
private def shift (x : Point) : Equiv.Perm Point :=
  ⟨translate x, translate x, twice x, twice x⟩
private theorem xor_after_move : ∀ (x : Point) (jt : Fin 5 × Point) (p : Point),
    translate x (pointImage jt p) = pointImage (jt.1, translate x jt.2) p := by decide +kernel

private theorem shift_mem {m : Nat} (x : Point) {B : Block} (hB : B ∈ orbit (ofMask m)) :
    (shift x).finsetCongr B ∈ orbit (ofMask m) := by
  obtain ⟨jt,_,rfl⟩ := mem_image.mp hB
  refine mem_image.mpr ⟨(jt.1,translate x jt.2),mem_univ _,?_⟩
  simp only [Equiv.finsetCongr_apply,Finset.map_eq_image,Finset.image_image]
  apply Finset.image_congr
  intro p _
  exact (xor_after_move x jt p).symm

private theorem preserves (x : Point) {B : Block} (hB : B ∈ H) :
    (shift x).finsetCongr B ∈ H := by
  rcases mem_union.mp hB with h|h
  · exact mem_union_left _ (shift_mem x h)
  · exact mem_union_right _ (shift_mem x h)

theorem outside_covers_points (D : Family) (hd : Index 5 D) (x : Point) :
    ∃ B ∈ D, x ∈ B ∧ B ∉ hostOf 33341 33847 := by
  obtain ⟨B,hB,zero,hout⟩ := center_outside _ (relabel_index (shift x) hd)
  obtain ⟨A,hA,rfl⟩ := mem_map.mp hB
  refine ⟨A,hA,?_,fun h => hout (preserves x h)⟩
  have h0 : ∀ x : Point, shift x x = 0 := by decide +kernel
  change (0 : Point) ∈ A.map (shift x).toEmbedding at zero
  rw [← h0 x] at zero
  obtain ⟨u,hu,he⟩ := Finset.mem_map.mp zero
  exact (shift x).injective he ▸ hu

theorem three_outside (D : Family) (hd : Index 5 D) :
    3 ≤ (D \ hostOf 33341 33847).card := by
  classical
  let E := D \ hostOf 33341 33847
  have e : E.biUnion id = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨B,hB,hx,ho⟩ := outside_covers_points D hd x
    exact mem_biUnion.mpr ⟨B,mem_sdiff.mpr ⟨hB,ho⟩,hx⟩
  have count := card_biUnion_le_card_mul E id 7 (fun B hB => (hd.1 B (mem_sdiff.mp hB).1).le)
  rw [e] at count
  change 16 ≤ E.card * 7 at count
  change 3 ≤ E.card
  omega

end Design16.Halving
#print axioms Design16.Halving.three_outside
