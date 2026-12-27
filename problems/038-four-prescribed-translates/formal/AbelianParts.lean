import AbelianConnected

/-! # Counting the tree components of all the translates -/
namespace AbelianTriple
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {S T A B : Finset G}

def Separate (S T A : Finset G) : Prop :=
  Disjoint (sums A T) (sums (S \ A) T)

lemma Separate.inside (outer : Separate S T A) (sub : B ⊆ A) (inner : Separate A T B) :
    Separate S T B := by
  apply disjoint_left.mpr
  intro z hz other
  obtain ⟨y,hy,j,hj,eq⟩ := mem_sums.mp other
  obtain ⟨ys,yb⟩ := mem_sdiff.mp hy
  by_cases h : y ∈ A
  · exact disjoint_left.mp inner hz (mem_sums.mpr ⟨y,mem_sdiff.mpr ⟨h,yb⟩,j,hj,eq⟩)
  · exact disjoint_left.mp outer (sums_mono sub T hz)
      (mem_sums.mpr ⟨y,mem_sdiff.mpr ⟨ys,h⟩,j,hj,eq⟩)

open scoped Classical in
noncomputable def parts (S T : Finset G) :=
  S.powerset.filter fun A => Connected A T ∧ Separate S T A

lemma mem_parts : A ∈ parts S T ↔ A ⊆ S ∧ Connected A T ∧ Separate S T A := by
  classical
  simp only [parts,mem_filter,mem_powerset]

/-- The smallest separated row set containing a given row is connected. -/
lemma covered {x : G} (hx : x ∈ S) (T : Finset G) :
    ∃ A ∈ parts S T, x ∈ A := by
  classical
  let P := S.powerset.filter fun A => x ∈ A ∧ Separate S T A
  have self : S ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hx,?_⟩
    simp [Separate,sums]
  obtain ⟨A,hA,least⟩ := exists_min_image P Finset.card ⟨S,self⟩
  obtain ⟨sub,xa,isol⟩ := mem_filter.mp hA
  have aS := mem_powerset.mp sub
  refine ⟨A,mem_parts.mpr ⟨aS,⟨⟨x,xa⟩,?_⟩,isol⟩,xa⟩
  intro B ba ne proper cut
  have cut' : Separate A T B := cut
  by_cases xb : x ∈ B
  · have bP : B ∈ P := mem_filter.mpr
      ⟨mem_powerset.mpr (ba.trans aS),xb,isol.inside ba cut'⟩
    exact proper (eq_of_subset_of_card_le ba (least B bP))
  · have ca : A \ B ⊆ A := sdiff_subset
    have second : Separate A T (A \ B) := by
      have small : A \ (A \ B) ⊆ B := by
        intro y hy
        obtain ⟨ya,h⟩ := mem_sdiff.mp hy
        exact of_not_not fun yb => h (mem_sdiff.mpr ⟨ya,yb⟩)
      exact Disjoint.mono_right (sums_mono small T) cut.symm
    have cP : A \ B ∈ P := mem_filter.mpr
      ⟨mem_powerset.mpr (ca.trans aS),mem_sdiff.mpr ⟨xa,xb⟩,isol.inside ca second⟩
    have eq := eq_of_subset_of_card_le ca (least _ cP)
    obtain ⟨z,hz⟩ := ne
    have inC : z ∈ A \ B := eq.symm ▸ ba hz
    exact (mem_sdiff.mp inC).2 hz

lemma whole (c : Connected A T) (sub : A ⊆ S) (sep : Separate S T B)
    (meet : (A ∩ B).Nonempty) : A ⊆ B := by
  by_contra no
  have proper : A ∩ B ≠ A := fun h => no (by rw [← h]; exact inter_subset_right)
  apply c.2 (A ∩ B) inter_subset_left meet proper
  have side : A \ (A ∩ B) ⊆ S \ B := by
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨sub u, fun xB => v (mem_inter.mpr ⟨u,xB⟩)⟩
  exact Disjoint.mono (sums_mono inter_subset_right T) (sums_mono side T) sep

lemma distinct_parts (ha : A ∈ parts S T) (hb : B ∈ parts S T) (ne : A ≠ B) :
    Disjoint A B := by
  obtain ⟨aS,ac,a⟩ := mem_parts.mp ha
  obtain ⟨bS,bc,b⟩ := mem_parts.mp hb
  apply disjoint_left.mpr
  intro x xa xb
  exact ne (Subset.antisymm (whole ac aS b ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩)
    (whole bc bS a ⟨x,mem_inter.mpr ⟨xb,xa⟩⟩))

lemma distinct_sums (ha : A ∈ parts S T) (hb : B ∈ parts S T) (ne : A ≠ B) :
    Disjoint (sums A T) (sums B T) := by
  have sub : B ⊆ S \ A := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_parts.mp hb).1 hx,
      disjoint_left.mp (distinct_parts hb ha ne.symm) hx⟩
  exact Disjoint.mono_right (sums_mono sub T) (mem_parts.mp ha).2.2

lemma row_total (S T : Finset G) : ∑ C ∈ parts S T, C.card = S.card := by
  have same : (parts S T).biUnion id = S := by
    ext x
    rw [mem_biUnion]
    exact ⟨fun ⟨C,hc,hx⟩ => (mem_parts.mp hc).1 hx,fun hx => covered hx T⟩
  have pairwise : (parts S T : Set (Finset G)).PairwiseDisjoint id :=
    fun _ ha _ hb ne => distinct_parts ha hb ne
  exact (card_biUnion pairwise).symm.trans (congrArg Finset.card same)

lemma sums_total (S T : Finset G) :
    ∑ C ∈ parts S T, (sums C T).card = (sums S T).card := by
  have same : (parts S T).biUnion (fun C => sums C T) = sums S T := by
    ext z
    rw [mem_biUnion]
    constructor
    · rintro ⟨C,hc,hz⟩
      exact sums_mono (mem_parts.mp hc).1 T hz
    · intro h
      obtain ⟨x,hx,i,hi,e⟩ := mem_sums.mp h
      obtain ⟨C,hc,xc⟩ := covered hx T
      exact ⟨C,hc,mem_sums.mpr ⟨x,xc,i,hi,e⟩⟩
  have pairwise : (parts S T : Set (Finset G)).PairwiseDisjoint (fun C => sums C T) :=
    fun _ ha _ hb ne => distinct_sums ha hb ne
  exact (card_biUnion pairwise).symm.trans (congrArg Finset.card same)

/-- F consists of precisely the tree components, distinguished by peeling
rather than by their numerical surplus. This includes the empty input. -/
theorem tree_count (S T : Finset G) (ap : Free S) (f : Free T) (n : T.card = 3) :
    ∃ F : Finset (Finset G),
      (∀ C : Finset G, C ∈ F ↔ C ⊆ S ∧ Connected C T ∧ Separate S T C ∧ Peels C T) ∧
      (sums S T).card = 2*S.card + F.card := by
  classical
  let F := (parts S T).filter fun C => Peels C T
  refine ⟨F,fun C => by simp only [F,mem_filter,mem_parts,and_assoc],?_⟩
  have each : ∀ C ∈ parts S T,
      (sums C T).card = C.card + C.card + (if Peels C T then 1 else 0) := by
    intro C hc
    obtain ⟨sub,conn,_⟩ := mem_parts.mp hc
    obtain ⟨bound,iff⟩ := connected_excess C T (ap.subset sub) f n conn
    by_cases h : Peels C T
    · simp only [h, ↓reduceIte, iff.mpr h,two_mul]
    · simp only [h, ↓reduceIte,add_zero,← two_mul]
      exact bound.resolve_right (mt iff.mp h)
  have tally : ∑ C ∈ parts S T, (if Peels C T then 1 else 0 : ℕ) = F.card := by
    rw [← sum_filter]
    exact (card_eq_sum_ones F).symm
  rw [← sums_total,sum_congr rfl each,sum_add_distrib,sum_add_distrib,row_total,tally,two_mul]

end AbelianTriple
