import SmallCorePrefix
import RelabelCover

/-! A least orbit choice is complete even when the ordered pool is not invariant. -/
namespace CoverForty.SmallCore

open Finset Incidence

def move (e : Equiv.Perm Block) (S : Mask) : Mask := S.map e.toEmbedding

def moveFamily (e : Equiv.Perm Block) (F : Finset Mask) : Finset Mask :=
  F.map (Equiv.finsetCongr e).toEmbedding

def fixes (P : Finset Mask) (e : Equiv.Perm Block) : Prop :=
  ∀ S ∈ P, move e S = S

def sameCell (P : Finset Mask) (a b : Block) : Prop :=
  ∀ S ∈ P, a ∈ S ↔ b ∈ S

/-- A mask uses the first available coordinates of every prefix cell. -/
def cellCanonical (P : Finset Mask) (S : Mask) : Prop :=
  ∀ a b : Block, a.val < b.val → sameCell P a b → b ∈ S → a ∈ S

def maskWeight (S : Mask) : ℕ := ∑ i ∈ S, 2 ^ i.val

private theorem diff_weight_lt {S T : Mask} {a : Block} (ha : a ∈ S \ T)
    (largest : ∀ b ∈ T \ S, b.val < a.val) : maskWeight T < maskWeight S := by
  let e : Block ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have small : (∑ i ∈ (T \ S).map e, 2 ^ i) < 2 ^ a.val := by
    apply Nat.geomSum_lt (by decide)
    intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hi
    exact largest b hb
  have big : (2 : ℕ)^a.val ≤ ∑ i ∈ S \ T, 2 ^ i.val :=
    single_le_sum (f := fun i => (2 : ℕ)^i.val) (fun _ _ => Nat.zero_le _) ha
  apply sum_sdiff_lt_sum_sdiff.mp
  rw [sum_map] at small
  exact small.trans_le big

theorem maskWeight_injective : Function.Injective maskWeight := by
  intro S T eq
  by_contra ne
  let D := (S \ T) ∪ (T \ S)
  have existsDiff : D.Nonempty := by
    by_contra no
    apply ne
    ext b
    constructor
    · intro h
      by_contra n
      exact no ⟨b,mem_union_left _ (mem_sdiff.mpr ⟨h,n⟩)⟩
    · intro h
      by_contra n
      exact no ⟨b,mem_union_right _ (mem_sdiff.mpr ⟨h,n⟩)⟩
  let a := D.max' existsDiff
  have largest (b : Block) (hb : b ∈ D) (hne : b ≠ a) : b.val < a.val :=
    lt_of_le_of_ne (le_max' D b hb) (fun eq => hne (Fin.ext eq))
  rcases mem_union.mp (max'_mem D existsDiff) with ha | ha
  · have lt := diff_weight_lt ha (fun b hb => largest b (mem_union_right _ hb)
      (fun h => (mem_sdiff.mp (h ▸ hb : a ∈ T \ S)).2 (mem_sdiff.mp ha).1))
    exact lt.ne eq.symm
  · have lt := diff_weight_lt ha (fun b hb => largest b (mem_union_left _ hb)
      (fun h => (mem_sdiff.mp (h ▸ hb : a ∈ S \ T)).2 (mem_sdiff.mp ha).1))
    exact lt.ne eq

@[simp] theorem move_refl (S : Mask) : move (Equiv.refl Block) S = S := by
  simp [move]

theorem move_trans (a b : Equiv.Perm Block) (S : Mask) :
    move (a.trans b) S = move b (move a S) := by
  unfold move
  rw [map_map]
  rfl

theorem fixes_trans {P : Finset Mask} {a b : Equiv.Perm Block} (ha : fixes P a)
    (hb : fixes P b) : fixes P (a.trans b) := by
  intro S hs
  rw [move_trans,ha S hs,hb S hs]

theorem mem_moveFamily {e : Equiv.Perm Block} {F : Finset Mask} {S : Mask} :
    S ∈ moveFamily e F ↔ ∃ T ∈ F, move e T = S := by
  simp only [moveFamily,mem_map]
  rfl

theorem fixes_cell_swap {P : Finset Mask} {a b : Block} (cell : sameCell P a b) :
    fixes P (Equiv.swap a b) := by
  intro S hs
  ext i
  obtain ⟨j,rfl⟩ := (Equiv.swap a b).surjective i
  simp only [move,mem_map_equiv]
  simp only [Equiv.symm_apply_apply]
  by_cases ja : j = a
  · subst j
    rw [Equiv.swap_apply_left]
    exact cell S hs
  by_cases jb : j = b
  · subst j
    rw [Equiv.swap_apply_right]
    exact (cell S hs).symm
  rw [Equiv.swap_apply_of_ne_of_ne ja jb]

private theorem move_swap_replace (S : Mask) {a b : Block} (ha : a ∉ S) (hb : b ∈ S) :
    move (Equiv.swap a b) S = insert a (S.erase b) := by
  have ne : a ≠ b := fun eq => ha (eq.symm ▸ hb)
  ext i
  rw [show i ∈ move (Equiv.swap a b) S ↔ (Equiv.swap a b) i ∈ S by
    simp [move]]
  by_cases ia : i = a
  · subst i
    simp [hb]
  by_cases ib : i = b
  · subst i
    simp [ha,ne.symm]
  simp [Equiv.swap_apply_of_ne_of_ne ia ib,ia,ib]

private theorem swap_improves (S : Mask) {a b : Block} (lt : a.val < b.val)
    (ha : a ∉ S) (hb : b ∈ S) :
    maskWeight (move (Equiv.swap a b) S) < maskWeight S := by
  rw [move_swap_replace S ha hb,maskWeight,maskWeight,
    sum_insert (fun hit => ha (mem_of_mem_erase hit)), ← sum_erase_add _ _ hb]
  have small : (2 : ℕ)^a.val < 2^b.val := Nat.pow_lt_pow_right (by decide) lt
  omega

/-- After choosing a least eligible row over the stabilizer orbit, every further
coordinate relabeling that fixes the chosen row preserves the strict cutoff. -/
theorem next_cell_canonical (P : Finset Mask) (F : Finset Mask) (phase : Mask → Prop)
    (eligible : ∃ x ∈ F, phase x)
    (preserved : ∀ e : Equiv.Perm Block, fixes P e → ∀ x, phase x → phase (move e x)) :
    ∃ e : Equiv.Perm Block, fixes P e ∧ ∃ x ∈ moveFamily e F,
      phase x ∧ cellCanonical P x ∧
      ∀ e' : Equiv.Perm Block, fixes (insert x P) e' →
        ∀ y ∈ moveFamily e' ((moveFamily e F).erase x), phase y → maskWeight x < maskWeight y := by
  classical
  let Q (n : ℕ) := ∃ e : Equiv.Perm Block, fixes P e ∧ ∃ x ∈ moveFamily e F,
    phase x ∧ maskWeight x = n
  have possible : ∃ n, Q n := by
    obtain ⟨x,hx,hp⟩ := eligible
    exact ⟨maskWeight x,Equiv.refl _,by intro S _; simp, x,
      mem_moveFamily.mpr ⟨x,hx,move_refl x⟩,hp,rfl⟩
  obtain ⟨e,he,x,hx,hp,key⟩ := Nat.find_spec possible
  have best {e' : Equiv.Perm Block} (fixed : fixes P e')
      {y : Mask} (hy : y ∈ moveFamily e' (moveFamily e F)) (yp : phase y) :
      maskWeight x ≤ maskWeight y := by
    rw [key]
    apply Nat.find_min'
    refine ⟨e.trans e',fixes_trans he fixed,y,?_,yp,rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_moveFamily.mp hy
    obtain ⟨v,hv,rfl⟩ := mem_moveFamily.mp hz
    exact mem_moveFamily.mpr ⟨v,hv,move_trans e e' v⟩
  refine ⟨e,he,x,hx,hp,?_,?_⟩
  · intro a b lt cell hb
    by_contra ha
    let swap := Equiv.swap a b
    have fs : fixes P swap := fixes_cell_swap cell
    have hmem := (mem_moveFamily (e := swap)).mpr ⟨x,hx,rfl⟩
    exact (best fs hmem (preserved swap fs x hp)).not_gt (swap_improves x lt ha hb)
  · intro e' he' y hy yp
    obtain ⟨z,hz,rfl⟩ := mem_moveFamily.mp hy
    obtain ⟨notx,hz⟩ := mem_erase.mp hz
    have cutoff := best (fun T ht => he' T (mem_insert_of_mem ht))
      (mem_moveFamily.mpr ⟨z,hz,rfl⟩) yp
    refine lt_of_le_of_ne cutoff (fun eq => notx ?_)
    have same := maskWeight_injective eq
    have xx := he' x (mem_insert_self _ _)
    have inj : Function.Injective (move e') := map_injective e'.toEmbedding
    exact inj (same.symm.trans xx.symm)

instance (P : Finset Mask) (a b : Block) : Decidable (sameCell P a b) := by
  unfold sameCell
  infer_instance

instance (P : Finset Mask) (S : Mask) : Decidable (cellCanonical P S) := by
  unfold cellCanonical
  infer_instance

theorem move_excess (e : Equiv.Perm Block) (S T : Mask) :
    rowExcess (move e S) (move e T) = rowExcess S T := by
  simp only [rowExcess,move, ← map_inter,card_map]

theorem fixed_anchor_charge {P D : Finset Mask} (sub : D ⊆ P) {e : Equiv.Perm Block}
    (fixed : fixes P e) (S : Mask) :
    (∑ T ∈ D, rowExcess T (move e S)) = ∑ T ∈ D, rowExcess T S := by
  apply sum_congr rfl
  intro T hT
  simpa only [fixed T (sub hT)] using move_excess e T S

theorem relabel_low (B : Blocks) (e : Equiv.Perm Block) : low (relabel B e) = low B := by
  ext x
  have same : rank (relabel B e) x = rank B x := by simp [rank,relabel_row]
  constructor
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,same ▸ (mem_filter.mp h).2⟩
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,same.symm ▸ (mem_filter.mp h).2⟩

theorem relabel_prefixRows {B : Blocks} {P : Finset Point} {e : Equiv.Perm Block}
    (fixed : fixes (prefixRows B P).toFinset e) : prefixRows (relabel B e) P = prefixRows B P := by
  unfold prefixRows
  apply Multiset.map_congr rfl
  intro x hx
  rw [relabel_row]
  apply fixed
  exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)

theorem relabel_futureRows (B : Blocks) (K : Finset Point) (e : Equiv.Perm Block) :
    K.image (row (relabel B e)) = moveFamily e (K.image (row B)) := by
  ext x
  rw [mem_moveFamily]
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨row B y,mem_image_of_mem _ hy,(relabel_row B e y).symm⟩
  · rintro ⟨T,hT,eT⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hT
    exact mem_image.mpr ⟨y,hy,(relabel_row B e y).trans eT⟩

theorem relabel_admissible {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {P K : Finset Point} (pLow : P ⊆ low B) (kLow : K ⊆ low B)
    (separated : Disjoint P K) (unique : ∀ x ∈ K, ∀ y, row B y = row B x → y = x)
    {e : Equiv.Perm Block} (fixed : fixes (prefixRows B P).toFinset e) :
    Admissible (prefixRows B P) (moveFamily e (K.image (row B))) := by
  rw [← relabel_prefixRows fixed,← relabel_futureRows]
  have unique' (x : Point) (hx : x ∈ K) (y : Point)
      (eq : row (relabel B e) y = row (relabel B e) x) : y = x := by
    rw [relabel_row,relabel_row] at eq
    exact unique x hx y (map_injective _ eq)
  exact (physical_admissible (B := relabel B e) (fun i => cap (e.symm i)) (relabel_cov cov e)
    (by rwa [relabel_low]) (by rwa [relabel_low]) separated unique').1

theorem relabel_matching {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {P K : Finset Point} (pLow : P ⊆ low B) (kLow : K ⊆ low B)
    {e : Equiv.Perm Block} (fixed : fixes (prefixRows B P).toFinset e) :
    tripleMatching ((prefixRows B P).toFinset ∪ moveFamily e (K.image (row B))) := by
  rw [← relabel_prefixRows fixed,← relabel_futureRows]
  exact physical_matching (B := relabel B e) (fun i => full (e.symm i)) (relabel_cov cov e)
    (by rwa [relabel_low]) (by rwa [relabel_low])

theorem prefixRows_insert (B : Blocks) {P : Finset Point} {x : Point} (out : x ∉ P) :
    prefixRows B (insert x P) = row B x ::ₘ prefixRows B P := by
  rw [prefixRows,insert_val_of_notMem out,Multiset.map_cons]
  rfl

theorem futureRows_erase {B : Blocks} {K : Finset Point} {x : Point}
    (unique : ∀ y ∈ K, row B y = row B x → y = x) :
    (K.erase x).image (row B) = (K.image (row B)).erase (row B x) := by
  ext T
  simp only [mem_image,mem_erase]
  constructor
  · rintro ⟨y,⟨yne,hy⟩,rfl⟩
    exact ⟨fun eq => yne (unique y hy eq),⟨y,hy,rfl⟩⟩
  · rintro ⟨ne,y,hy,rfl⟩
    exact ⟨y,⟨fun h => ne (congrArg (row B) h),hy⟩,rfl⟩

#print axioms next_cell_canonical
#print axioms relabel_admissible

end CoverForty.SmallCore
