import GradedSixPacking

namespace CoverForty.GradedPrice
open Finset Incidence PriceCertificate BranchPrice

inductive SixLeaf where
  | base (leaf : Leaf)
  | packed (price : Dual) (weights : List (ℕ × ℕ))

private def cachedWeight (weights : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
  (weights.lookup m).getD 0

def checkSixLeaf (s : State) : SixLeaf → Prop
  | .base l => checkRawLeaf s l
  | .packed p weights =>
      (∀ m ∈ s.lows, 0 < rawDeficit s p m → weights.lookup m = some (rawDeficit s p m)) ∧
      packCheck s (cachedWeight weights) ((40 - s.fixed.length)*p.unit - p.remaining s)
        ∅ (weights.map Prod.fst) = true ∧
      ∀ m ∈ s.transversals, rawHigh s p 5 m = true

instance (s : State) (l : SixLeaf) : Decidable (checkSixLeaf s l) := by
  rcases l with l | p
  · exact inferInstanceAs (Decidable (checkRawLeaf s l))
  · unfold checkSixLeaf
    infer_instance

private theorem fixed_total {B : Blocks} {s : State} (r : s.Realized B)
    (f : Finset Block → ℕ) :
    (s.fixed.map fun m => f (maskRow m)).sum = ∑ x ∈ r.placed.toFinset, f (row B x) := by
  rw [List.sum_toFinset _ r.distinct]
  simpa only [List.map_map,Function.comp_def] using
    (congrArg (fun rows : List (Finset Block) => (rows.map f).sum) r.placement).symm

set_option maxHeartbeats 1500000 in
private theorem packedLeaf_sound {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (s : State) (p : Dual) (weights : List (ℕ × ℕ)) (r : s.Realized B)
    (valid : checkSixLeaf s (.packed p weights)) : False := by
  classical
  obtain ⟨complete,packing,highPaid⟩ := valid
  let S : Finset Point := univ \ r.placed.toFinset
  let L := S.filter (fun x => rank B x = 4)
  let A := L.filter (fun x => p.bill s (row B x) < p.unit)
  let cheap := weights.map Prod.fst
  have outside (x : Point) (hx : x ∈ S) : x ∉ r.placed := by
    simpa using (mem_sdiff.mp hx).2
  have unique : Set.InjOn (row B) {x | x ∈ S ∧ rank B x = 4} :=
    fun x hx y hy eq => r.distinctLow ⟨outside x hx.1,hx.2⟩ ⟨outside y hy.1,hy.2⟩ eq
  have decoded (x : ↥A) : ∃ m ∈ cheap, row B x = maskRow m ∧
      cachedWeight weights m = p.unit - p.bill s (row B x) := by
    obtain ⟨low,under⟩ := mem_filter.mp x.2
    obtain ⟨mem,lo⟩ := mem_filter.mp low
    have out := outside x mem
    obtain ⟨m,hm,eq⟩ := r.lowComplete x out lo
    have can : rawLow s m := by
      apply (rawLow_eq s m).mpr
      rw [← eq]
      exact (mem_filter.mp (physical_low r cap cov out lo)).2
    have deficit : rawDeficit s p m = p.unit - p.bill s (row B x) := by
      unfold rawDeficit
      rw [rawBill_eq,← eq]
      simp only [show 0 < p.unit - p.bill s (row B x) by omega,ite_true,ite_eq_left can]
    have cached := complete m hm (by rw [deficit]; omega)
    have listed : (weights.lookup m).isSome := by simp [cached]
    obtain ⟨entry,inList,key⟩ := List.lookup_isSome_iff.mp listed
    refine ⟨m,List.mem_map.mpr ⟨entry,inList,(beq_iff_eq.mp key).symm⟩,eq,?_⟩
    simp [cachedWeight,cached,deficit]
  choose mask available same price using decoded
  have inj : Function.Injective mask := by
    intro x y eq
    apply Subtype.ext
    have xL := (mem_filter.mp x.2).1
    have yL := (mem_filter.mp y.2).1
    apply unique (mem_filter.mp xL) (mem_filter.mp yL)
    rw [same x,same y,eq]
  let M := (univ : Finset ↥A).image mask
  have allCheap : M ⊆ cheap.toFinset := by
    intro m hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact List.mem_toFinset.mpr (available x)
  have legal : LowPack s M := by
    intro m hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    constructor
    · intro n hn
      obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_of_mem_erase hn)
      intro null
      have pos := positive_hits cov x y
      rw [hits,same x,same y,← maskRow_and,null,maskRow_zero,card_empty] at pos
      omega
    · let others := (univ : Finset ↥A).erase x
      have maskCharge (y : ↥A) : maskExtra (mask y) (mask x) = excess B x y := by
        rw [maskExtra_eq,← same y,← same x]
        simp [extraUse,excess,hits,inter_comm]
      have physicalCharge (y : Point) : extraUse (row B y) (maskRow (mask x)) = excess B x y := by
        rw [← same x]
        simp [extraUse,excess,hits,inter_comm]
      have fixedCost : (s.fixed.map fun t => maskExtra t (mask x)).sum =
          ∑ y ∈ r.placed.toFinset, excess B x y := by
        simp_rw [maskExtra_eq]
        rw [fixed_total r (fun T => extraUse T (maskRow (mask x)))]
        simp only [physicalCharge]
      rw [fixedCost,← image_erase inj]
      rw [sum_image (fun a _ b _ eq => inj eq)]
      simp only [maskCharge]
      have swap : (∑ y ∈ others.image Subtype.val, excess B x y) = ∑ y ∈ others, excess B x y :=
        sum_image (fun _ _ _ _ eq => Subtype.ext eq)
      change _ + (∑ y ∈ others, excess B x y) ≤ _
      rw [← swap]
      have inclF : r.placed.toFinset ⊆ univ.erase (x : Point) := by
        intro y hy
        refine mem_erase.mpr ⟨?_,mem_univ _⟩
        intro eq
        have hxS := (mem_filter.mp ((mem_filter.mp x.2).1)).1
        exact outside x hxS (List.mem_toFinset.mp (eq ▸ hy))
      have inclO : others.image Subtype.val ⊆ univ.erase (x : Point) := by
        intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        exact mem_erase.mpr ⟨fun eq => (mem_erase.mp hz).1 (Subtype.ext eq),mem_univ _⟩
      have dis : Disjoint r.placed.toFinset (others.image Subtype.val) := by
        apply disjoint_left.mpr
        intro y hy hz
        obtain ⟨z,_,rfl⟩ := mem_image.mp hz
        exact outside z (mem_filter.mp ((mem_filter.mp z.2).1)).1 (List.mem_toFinset.mp hy)
      rw [← sum_union dis]
      have upper := sum_le_sum_of_subset (f := excess B x) (union_subset inclF inclO)
      have b := row_budget cap cov x
      have lo := (mem_filter.mp ((mem_filter.mp x.2).1)).2
      rw [lo] at b
      omega
  have packed := packCheck_sound packing allCheap (by simp) (by simpa using legal)
  let actualLows := L.image (row B)
  have deficit : (∑ R ∈ actualLows, (p.unit - p.bill s R)) = ∑ m ∈ M, cachedWeight weights m := by
    rw [sum_image (fun x hx y hy eq => unique (mem_filter.mp hx) (mem_filter.mp hy) eq)]
    rw [sum_image (fun x _ y _ eq => inj eq)]
    simp only [price]
    rw [sum_coe_sort A (fun x => p.unit - p.bill s (row B x))]
    unfold A
    rw [sum_filter (s := L)]
    apply sum_congr rfl
    intro x _
    by_cases h : p.bill s (row B x) < p.unit
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h,Nat.sub_eq_zero_of_le (by omega : p.unit ≤ p.bill s (row B x))]
  have high (x : Point) (hx : x ∈ S) (hi : 4 < rank B x) : p.unit ≤ p.bill s (row B x) := by
    obtain ⟨m,hm,sub⟩ := r.highComplete x (outside x hx) hi
    exact rawHigh_sound (physical_fit r cap cov (outside x hx)) hi sub (highPaid m hm)
  have count : S.card = 40 - s.fixed.length := by
    have sizes := congrArg List.length r.placement
    simp only [List.length_map] at sizes
    simp [S,card_sdiff_of_subset (subset_univ _),List.toFinset_card_of_nodup r.distinct,sizes]
  apply graded_leaf_contradiction S (fun x _ => min_rank cap cov x) unique actualLows
    (p.bill s) p.unit (p.remaining s) (fun x hx lo =>
      mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,lo⟩,rfl⟩) high (physical_remaining r cap cov p)
  rw [deficit,count]
  omega

theorem checkSixLeaf_sound {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (s : State) (l : SixLeaf)
    (r : s.Realized B) (valid : checkSixLeaf s l) : False := by
  rcases l with l | p
  · exact checkRawLeaf_sound cap cov s l r valid
  · exact packedLeaf_sound cap cov s p _ r valid

def checkSixTree : State → CaseTree SixLeaf → Prop := CaseTree.Valid checkSixLeaf

theorem exclude_graded_six {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (core : Fin 6 → ℕ) (coreInjective : Function.Injective (fun j => maskRow (core j)))
    (size : ∀ j, (maskRow (core j)).card = 4) (slots : Fin 6 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = maskRow (core j))
    (exactCount : (ElevenCore.doubledTypes B).card = 6)
    (tree : CaseTree SixLeaf) (valid : checkSixTree (State.initial core) tree) : False :=
  CaseTree.sound cov checkSixLeaf (checkSixLeaf_sound cap cov) tree _ valid
    (realize_initial cap cov core coreInjective size slots realizes exactCount)

#print axioms exclude_graded_six
end CoverForty.GradedPrice
