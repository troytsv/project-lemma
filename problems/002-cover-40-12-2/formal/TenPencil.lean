import Incidence

/-! Ten pairwise linearly intersecting four-sets reduce to six ternary words. -/

namespace CoverForty.TenPencil

open Finset Incidence

private abbrev Line := Fin 10

private def pencil (L : Line → Finset Block) (i : Block) : Finset Line :=
  univ.filter fun j => i ∈ L j

private theorem mem_pencil {L : Line → Finset Block} {i : Block} {j : Line} :
    j ∈ pencil L i ↔ i ∈ L j := by simp [pencil]

private theorem unique_intersection {L : Line → Finset Block}
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) {j k : Line} (hne : j ≠ k)
    {a b : Block} (aJ : a ∈ L j) (aK : a ∈ L k) (bJ : b ∈ L j) (bK : b ∈ L k) :
    a = b :=
  card_le_one.mp (linear j k hne).le a (mem_inter.mpr ⟨aJ,aK⟩) b (mem_inter.mpr ⟨bJ,bK⟩)

private theorem remainders_disjoint {L : Line → Finset Block}
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) (i : Block) :
    (↑(pencil L i) : Set Line).PairwiseDisjoint (fun j => (L j).erase i) := by
  intro j hj k hk hne
  apply disjoint_left.mpr
  intro a haj hak
  exact (mem_erase.mp haj).1 (unique_intersection linear hne
    (mem_erase.mp haj).2 (mem_erase.mp hak).2 (mem_pencil.mp hj) (mem_pencil.mp hk))

private theorem pencil_le_four {L : Line → Finset Block}
    (four : ∀ j, (L j).card = 4)
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) (i : Block) :
    (pencil L i).card ≤ 4 := by
  by_cases missing : ∃ j, i ∉ L j
  · obtain ⟨j, hj⟩ := missing
    let pieces (k : Line) := L k ∩ L j
    have disjoint : (↑(pencil L i) : Set Line).PairwiseDisjoint pieces := by
      intro k hk l hl hkl
      apply disjoint_left.mpr
      intro a ha hb
      have eq := unique_intersection linear hkl (mem_inter.mp ha).1 (mem_inter.mp hb).1
        (mem_pencil.mp hk) (mem_pencil.mp hl)
      exact hj (eq ▸ (mem_inter.mp ha).2)
    have size : ((pencil L i).biUnion pieces).card = (pencil L i).card := by
      rw [card_biUnion disjoint]
      trans ∑ _k ∈ pencil L i, 1
      · apply sum_congr rfl
        intro k hk
        exact linear k j (fun eq => hj (eq ▸ mem_pencil.mp hk))
      · simp
    rw [← size, ← four j]
    apply card_le_card
    intro a ha
    obtain ⟨_, _, h⟩ := mem_biUnion.mp ha
    exact (mem_inter.mp h).2
  · have all : pencil L i = univ :=
      eq_univ_of_forall fun j => mem_pencil.mpr (by_contra fun hj => missing ⟨j,hj⟩)
    have tooMany : ((pencil L i).biUnion (fun j => (L j).erase i)).card = 30 := by
      rw [card_biUnion (remainders_disjoint linear i)]
      trans ∑ _j ∈ pencil L i, 3
      · exact sum_congr rfl (fun j hj => by simp [card_erase_of_mem (mem_pencil.mp hj), four])
      · simp [all]
    have bound := card_le_univ ((pencil L i).biUnion (fun j => (L j).erase i))
    simp [tooMany] at bound

/-- A ten-line linear family of four-sets has a point of degree four. -/
theorem exists_four_line_pencil {L : Fin 10 → Finset Block}
    (four : ∀ j, (L j).card = 4)
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) :
    ∃ i : Block, (univ.filter fun j => i ∈ L j).card = 4 := by
  by_contra! none
  have bound (i : Block) : (pencil L i).card ≤ 3 :=
    Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (pencil_le_four four linear i) (none i))
  let l : Line := 0
  have mass : ∑ j, (L l ∩ L j).card = 13 := by
    have pieces (j : Line) (hj : j ∈ univ.erase l) : (L l ∩ L j).card = 1 :=
      linear l j (mem_erase.mp hj).1.symm
    have split := sum_erase_add (s := (univ : Finset Line))
      (f := fun j => (L l ∩ L j).card) (mem_univ l)
    rw [sum_congr rfl pieces] at split
    simpa [four] using split.symm
  have swap : ∑ j, (L l ∩ L j).card = ∑ i ∈ L l, (pencil L i).card := by
    have hits (j : Line) : (L l ∩ L j).card = ∑ i ∈ L l, if i ∈ L j then 1 else 0 := by
      rw [← sum_filter]
      simp [filter_mem_eq_inter]
    simp_rw [hits, pencil, card_filter]
    rw [sum_comm]
  have total := sum_le_sum (s := L l) fun i _ => bound i
  simp [four] at total
  omega

#print axioms exists_four_line_pencil


/-- Labels for a ten-row family after placing a four-line pencil at the center.
The outer words live in a domain of just 81 possible rows. -/
structure TernaryNormalization (L : Fin 10 → Finset Block) where
  center : Block
  pencilLine : Fin 4 → Fin 10
  outsideLine : Fin 6 → Fin 10
  symbol : Fin 4 → Fin 3 → Block
  word : Fin 6 → Fin 4 → Fin 3
  pencil_injective : Function.Injective pencilLine
  outside_injective : Function.Injective outsideLine
  line_partition : ∀ j, (∃ i, pencilLine i = j) ↔ ¬ ∃ k, outsideLine k = j
  symbols_injective : Function.Injective (fun p : Fin 4 × Fin 3 => symbol p.1 p.2)
  center_not_symbol : ∀ i a, symbol i a ≠ center
  pencil_eq : ∀ i, L (pencilLine i) = insert center (univ.image (symbol i))
  outside_eq : ∀ j, L (outsideLine j) = univ.image (fun i => symbol i (word j i))
  agrees_once : ∀ j k, j ≠ k → (univ.filter fun i => word j i = word k i).card = 1

/-- Every linear ten-row core is represented by four pencil rows and a six-word clique
in the graph on length-four ternary words joined when they agree exactly once. -/
theorem ternary_normalization {L : Fin 10 → Finset Block}
    (four : ∀ j, (L j).card = 4)
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) :
    Nonempty (TernaryNormalization L) := by
  classical
  obtain ⟨c, hc⟩ := exists_four_line_pencil four linear
  change (pencil L c).card = 4 at hc
  let P := pencil L c
  let O : Finset Line := univ \ P
  let ep : Fin 4 ≃ P := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  have oc : O.card = 6 := by simp [O, P, card_sdiff_of_subset (subset_univ _), hc]
  let eo : Fin 6 ≃ O := (Fintype.equivFinOfCardEq (by simpa using oc)).symm
  let p (i : Fin 4) : Line := ep i
  let o (j : Fin 6) : Line := eo j
  have pin (i : Fin 4) : c ∈ L (p i) := mem_pencil.mp (ep i).property
  have oout (j : Fin 6) : c ∉ L (o j) :=
    fun h => (mem_sdiff.mp (eo j).property).2 (mem_pencil.mpr h)
  have pinj : Function.Injective p := fun _ _ h => ep.injective (Subtype.ext h)
  have oinj : Function.Injective o := fun _ _ h => eo.injective (Subtype.ext h)
  let remainder (i : Fin 4) := (L (p i)).erase c
  have remCard (i : Fin 4) : (remainder i).card = 3 := by
    simp [remainder, card_erase_of_mem (pin i), four]
  let es (i : Fin 4) : Fin 3 ≃ remainder i :=
    (Fintype.equivFinOfCardEq (by simpa using remCard i)).symm
  let s (i : Fin 4) (a : Fin 3) : Block := es i a
  have sMem (i : Fin 4) (a : Fin 3) : s i a ∈ remainder i := (es i a).property
  have sep : Function.Injective (fun t : Fin 4 × Fin 3 => s t.1 t.2) := by
    intro ⟨i,a⟩ ⟨k,b⟩ h
    change s i a = s k b at h
    by_cases hik : i = k
    · subst k
      have hab := (es i).injective (Subtype.ext h)
      subst b
      rfl
    · have hdis := remainders_disjoint linear c (ep i).property (ep k).property (pinj.ne hik)
      exact False.elim (disjoint_left.mp hdis (sMem i a) (h.symm ▸ sMem k b))
  have chooseSymbol (j : Fin 6) (i : Fin 4) : ∃ a, s i a ∈ L (o j) := by
    have ne : p i ≠ o j := fun eq => oout j (eq ▸ pin i)
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (L (p i) ∩ L (o j)).card by simp [linear _ _ ne])
    have rem : a ∈ remainder i := mem_erase.mpr
      ⟨fun eq => oout j (eq ▸ (mem_inter.mp ha).2), (mem_inter.mp ha).1⟩
    refine ⟨(es i).symm ⟨a,rem⟩, ?_⟩
    change ((es i ((es i).symm ⟨a,rem⟩) : remainder i) : Block) ∈ L (o j)
    simpa using (mem_inter.mp ha).2
  choose w hw using chooseSymbol
  have wEq (j : Fin 6) : L (o j) = univ.image (fun i => s i (w j i)) := by
    have injective : Function.Injective (fun i => s i (w j i)) :=
      fun i k h => congrArg Prod.fst (@sep (i,w j i) (k,w j k) h)
    have count : (univ.image (fun i => s i (w j i))).card = 4 := by
      simp [card_image_of_injective _ injective]
    symm
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact hw j i
    · simp [count, four]
  refine ⟨⟨c,p,o,s,w,pinj,oinj,?_,sep,?_,?_,wEq,?_⟩⟩
  · intro j
    have ep' : (∃ i, p i = j) ↔ j ∈ P := by
      constructor
      · rintro ⟨i,rfl⟩
        exact (ep i).property
      · intro hj
        exact ⟨ep.symm ⟨j,hj⟩, congrArg Subtype.val (ep.apply_symm_apply ⟨j,hj⟩)⟩
    have eo' : (∃ i, o i = j) ↔ j ∈ O := by
      constructor
      · rintro ⟨i,rfl⟩
        exact (eo i).property
      · intro hj
        exact ⟨eo.symm ⟨j,hj⟩, congrArg Subtype.val (eo.apply_symm_apply ⟨j,hj⟩)⟩
    simp [ep', eo', O]
  · exact fun i a => (mem_erase.mp (sMem i a)).1
  · intro i
    have img : univ.image (s i) = remainder i := by
      ext a
      constructor
      · intro h
        obtain ⟨b,_,rfl⟩ := mem_image.mp h
        exact sMem i b
      · intro h
        refine mem_image.mpr ⟨(es i).symm ⟨a,h⟩, mem_univ _, ?_⟩
        exact congrArg Subtype.val ((es i).apply_symm_apply ⟨a,h⟩)
    rw [img, show remainder i = (L (p i)).erase c from rfl, insert_erase (pin i)]
  · intro j k hne
    have exactly : (L (o j) ∩ L (o k)).card = 1 := linear _ _ (oinj.ne hne)
    rw [← exactly]
    apply card_bij (fun i _ => s i (w j i))
    · intro i hi
      have eq := (mem_filter.mp hi).2
      exact mem_inter.mpr ⟨hw j i, eq ▸ hw k i⟩
    · intro a _ b _ h
      exact congrArg Prod.fst (@sep (a,w j a) (b,w j b) h)
    · intro a ha
      obtain ⟨i, _, he⟩ := mem_image.mp (wEq j ▸ (mem_inter.mp ha).1)
      obtain ⟨l, _, he'⟩ := mem_image.mp (wEq k ▸ (mem_inter.mp ha).2)
      have eq := @sep (i,w j i) (l,w k l) (he.trans he'.symm)
      have hpos := congrArg Prod.fst eq
      change i = l at hpos
      subst l
      have hv := congrArg Prod.snd eq
      exact ⟨i, mem_filter.mpr ⟨mem_univ _,hv⟩, he⟩

#print axioms ternary_normalization


def secondStarter (i : Fin 4) : Fin 3 := if i = 0 then 0 else 1

/-- Independently relabel pencil positions and the symbols in each position. -/
def TernaryNormalization.relabel {L : Fin 10 → Finset Block}
    (N : TernaryNormalization L) (position : Equiv.Perm (Fin 4))
    (letters : Fin 4 → Equiv.Perm (Fin 3)) : TernaryNormalization L where
  center := N.center
  pencilLine i := N.pencilLine (position i)
  outsideLine := N.outsideLine
  symbol i a := N.symbol (position i) ((letters i).symm a)
  word j i := letters i (N.word j (position i))
  pencil_injective := N.pencil_injective.comp position.injective
  outside_injective := N.outside_injective
  line_partition j := by
    rw [← N.line_partition j]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨position i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨position.symm i, by simpa using hi⟩
  symbols_injective := by
    intro ⟨i,a⟩ ⟨k,b⟩ h
    have e := @N.symbols_injective (position i, (letters i).symm a)
      (position k, (letters k).symm b) h
    have ik : i = k := position.injective (congrArg Prod.fst e)
    subst k
    have ab : a = b := (letters i).symm.injective (congrArg Prod.snd e)
    subst b
    rfl
  center_not_symbol i a := N.center_not_symbol _ _
  pencil_eq i := by
    rw [N.pencil_eq]
    congr 1
    ext a
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨letters i b, by simpa using hb⟩
    · rintro ⟨b, hb⟩
      exact ⟨(letters i).symm b, hb⟩
  outside_eq j := by
    rw [N.outside_eq]
    ext a
    simp only [mem_image, mem_univ, true_and, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨position.symm i, by simpa using hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨position i, hi⟩
  agrees_once j k hne := by
    rw [← N.agrees_once j k hne]
    apply card_bij (fun i _ => position i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (letters i).injective (mem_filter.mp hi).2⟩
    · intro _ _ _ _ eq
      exact position.injective eq
    · intro i hi
      refine ⟨position.symm i, mem_filter.mpr ⟨mem_univ _, ?_⟩, position.apply_symm_apply i⟩
      simpa using (mem_filter.mp hi).2

/-- The first two outside rows can be fixed to 0000 and 0111 while preserving the
exact reconstruction of the original core. -/
theorem normalized_starters {L : Fin 10 → Finset Block}
    (four : ∀ j, (L j).card = 4)
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) :
    ∃ N : TernaryNormalization L, (∀ i, N.word 0 i = 0) ∧
      (∀ i, N.word 1 i = secondStarter i) := by
  obtain ⟨N⟩ := ternary_normalization four linear
  have agrees := N.agrees_once 0 1 (by decide)
  obtain ⟨q, hq⟩ := card_eq_one.mp agrees
  have only (i : Fin 4) : N.word 0 i = N.word 1 i ↔ i = q := by
    have membership : i ∈ (univ.filter fun i => N.word 0 i = N.word 1 i) ↔ i = q := by
      rw [hq]
      simp
    simpa using membership
  let position := Equiv.swap (0 : Fin 4) q
  have pzero : position 0 = q := Equiv.swap_apply_left _ _
  let first (i : Fin 4) := Equiv.swap (N.word 0 (position i)) 0
  let letters (i : Fin 4) : Equiv.Perm (Fin 3) :=
    if h : i = 0 then first i else
      (first i).trans (Equiv.swap (first i (N.word 1 (position i))) 1)
  have firstZero (i : Fin 4) : first i (N.word 0 (position i)) = 0 :=
    Equiv.swap_apply_left _ _
  refine ⟨N.relabel position letters, ?_, ?_⟩
  · intro i
    change letters i (N.word 0 (position i)) = 0
    by_cases hi : i = 0
    · simp [letters, hi, firstZero]
    · have ne : first i (N.word 1 (position i)) ≠ 0 := by
        intro eq
        have h := (first i).injective (eq.trans (firstZero i).symm)
        have pos := (only (position i)).mp h.symm
        exact hi (position.injective (pos.trans pzero.symm))
      simp [letters, hi, firstZero, Equiv.swap_apply_of_ne_of_ne ne.symm (by decide : (0 : Fin 3) ≠ 1)]
  · intro i
    change letters i (N.word 1 (position i)) = secondStarter i
    by_cases hi : i = 0
    · subst i
      have eq := (only (position 0)).mpr pzero
      simp [letters, secondStarter, ← eq, firstZero]
    · simp [letters, secondStarter, hi]

#print axioms normalized_starters


abbrev Word := Fin 4 → Fin 3

def WordAdjacent (u v : Word) : Prop := (univ.filter fun i => u i = v i).card = 1

instance (u v : Word) : Decidable (WordAdjacent u v) := by
  unfold WordAdjacent
  infer_instance

/-- The thirteen words that can extend the normalized two-word starter. -/
def starterCandidates : Finset Word :=
  univ.filter fun u => WordAdjacent u (fun _ => 0) ∧ WordAdjacent u secondStarter

theorem starterCandidates_card : starterCandidates.card = 13 := by decide

def starterCompletions : Finset (Finset Word) :=
  (starterCandidates.powersetCard 4).filter
    fun S => ∀ u ∈ S, ∀ v ∈ S, u ≠ v → WordAdjacent u v

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem starterCompletions_card : starterCompletions.card = 70 := by decide +kernel

/-- Every arbitrary linear ten-core maps to one of the 70 explicitly defined
four-word completions of the two normalized starters. -/
theorem normalization_in_starterCompletions {L : Fin 10 → Finset Block}
    (four : ∀ j, (L j).card = 4)
    (linear : ∀ j k, j ≠ k → (L j ∩ L k).card = 1) :
    ∃ N : TernaryNormalization L, (∀ i, N.word 0 i = 0) ∧
      (∀ i, N.word 1 i = secondStarter i) ∧
      (univ.image fun j : Fin 4 => N.word (j.addNat 2)) ∈ starterCompletions := by
  obtain ⟨N, h0, h1⟩ := normalized_starters four linear
  refine ⟨N, h0, h1, ?_⟩
  simp only [starterCompletions, mem_filter, mem_powersetCard]
  have shift_injective : Function.Injective (fun j : Fin 4 => j.addNat 2) := by
    intro a b eq
    apply Fin.ext
    have hv := congrArg Fin.val eq
    simp only [Fin.val_addNat] at hv
    omega
  have word_injective : Function.Injective N.word := by
    intro j k eq
    by_contra! ne
    have h := N.agrees_once j k ne
    simp [eq] at h
  have injective : Function.Injective (fun j : Fin 4 => N.word (j.addNat 2)) :=
    word_injective.comp shift_injective
  refine ⟨⟨?_, by rw [card_image_of_injective _ injective]; simp⟩, ?_⟩
  · intro u hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    have hz : j.addNat 2 ≠ (0 : Fin 6) := by
      intro eq
      have hv := congrArg Fin.val eq
      simp only [Fin.val_addNat, Fin.val_zero] at hv
      omega
    have ho : j.addNat 2 ≠ (1 : Fin 6) := by
      intro eq
      have hv := congrArg Fin.val eq
      simp only [Fin.val_addNat, Fin.val_one] at hv
      omega
    have a := N.agrees_once (j.addNat 2) 0 hz
    have b := N.agrees_once (j.addNat 2) 1 ho
    simp only [h0, h1] at a b
    simp only [starterCandidates, mem_filter, mem_univ, true_and, WordAdjacent]
    exact ⟨a,b⟩
  · intro u hu v hv ne
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    obtain ⟨k, _, rfl⟩ := mem_image.mp hv
    exact N.agrees_once _ _ (fun eq => ne (congrArg N.word eq))

#print axioms starterCompletions_card
#print axioms normalization_in_starterCompletions

end CoverForty.TenPencil
