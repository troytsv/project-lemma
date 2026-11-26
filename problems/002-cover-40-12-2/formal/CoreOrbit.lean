import DoubledLinear

open Finset
namespace CoverForty.Incidence

/-- The two membership bits of a block coordinate in an ordered pair of rows. -/
def pairBit (T E : Finset Block) (i : Block) : Bool × Bool :=
  (decide (i ∈ T), decide (i ∈ E))

def pairCell (T E : Finset Block) (b : Bool × Bool) : Finset Block :=
  univ.filter fun i => pairBit T E i = b

/-- Cell sizes completely determine the orbit of an ordered pair of rows. -/
theorem pairCellCards_iff_relabel {T E T' E' : Finset Block} :
    (∀ b, (pairCell T E b).card = (pairCell T' E' b).card) ↔
      ∃ e : Equiv.Perm Block, ∀ i, pairBit T' E' (e i) = pairBit T E i := by
  classical
  constructor
  · intro h
    let asCell (A B : Finset Block) (b : Bool × Bool) :
        {i : Block // pairBit A B i = b} ≃ ↥(pairCell A B b) :=
      Equiv.subtypeEquivRight (fun i => by simp [pairCell])
    let cellEquiv (b : Bool × Bool) :
        {i : Block // pairBit T E i = b} ≃ {i : Block // pairBit T' E' i = b} :=
      (asCell T E b).trans ((Fintype.equivOfCardEq (by simpa using h b)).trans (asCell T' E' b).symm)
    let e : Equiv.Perm Block := (Equiv.sigmaFiberEquiv (pairBit T E)).symm.trans
      ((Equiv.sigmaCongrRight cellEquiv).trans (Equiv.sigmaFiberEquiv (pairBit T' E')))
    exact ⟨e, fun i => (cellEquiv (pairBit T E i) ⟨i, rfl⟩).property⟩
  · rintro ⟨e, he⟩ b
    let eb : ↥(pairCell T E b) ≃ ↥(pairCell T' E' b) :=
      Equiv.subtypeEquiv e (fun i => by simp [pairCell, he])
    simpa using Fintype.card_congr eb

/-- The coordinate stabilizer of an ordered row pair acts within its four cells. -/
theorem fixes_pair_iff_preserves_cells (T E : Finset Block) (e : Equiv.Perm Block) :
    (T.map e.toEmbedding = T ∧ E.map e.toEmbedding = E) ↔
      ∀ i, pairBit T E (e i) = pairBit T E i := by
  have mem (S : Finset Block) (i : Block) : e i ∈ S.map e.toEmbedding ↔ i ∈ S := by simp
  constructor
  · rintro ⟨ht, he⟩ i
    have ht' := mem T i
    have he' := mem E i
    rw [ht] at ht'
    rw [he] at he'
    simp [pairBit, ht', he']
  · intro h
    have left (i : Block) : e i ∈ T ↔ i ∈ T := by
      simpa [pairBit] using congrArg Prod.fst (h i)
    have right (i : Block) : e i ∈ E ↔ i ∈ E := by
      simpa [pairBit] using congrArg Prod.snd (h i)
    constructor
    · ext j
      obtain ⟨i, rfl⟩ := e.surjective j
      exact (mem T i).trans (left i).symm
    · ext j
      obtain ⟨i, rfl⟩ := e.surjective j
      exact (mem E i).trans (right i).symm

def pairRepresentativeLeft : Finset Block := {0, 1, 2, 3}
def pairRepresentativeRight : Finset Block := {0, 4, 5, 6}

theorem linear_pair_cell_sizes {T E : Finset Block}
    (ht : T.card = 4) (he : E.card = 4) (hi : (T ∩ E).card = 1) :
    (pairCell T E (true, true)).card = 1 ∧
    (pairCell T E (true, false)).card = 3 ∧
    (pairCell T E (false, true)).card = 3 ∧
    (pairCell T E (false, false)).card = 8 := by
  have h11 : pairCell T E (true, true) = T ∩ E := by ext i; simp [pairCell, pairBit]
  have h10 : pairCell T E (true, false) = T \ E := by ext i; simp [pairCell, pairBit]
  have h01 : pairCell T E (false, true) = E \ T := by ext i; simp [pairCell, pairBit, and_comm]
  have h00 : pairCell T E (false, false) = (T ∪ E)ᶜ := by
    ext i
    simp [pairCell, pairBit]
  rw [h11, h10, h01, h00, card_compl]
  have d1 := card_sdiff_add_card_inter T E
  have d2 := card_sdiff_add_card_inter E T
  rw [inter_comm E T] at d2
  have u := card_union_add_card_inter T E
  simp only [Fintype.card_fin]
  omega

theorem linear_pair_normalizes {T E : Finset Block}
    (ht : T.card = 4) (he : E.card = 4) (hi : (T ∩ E).card = 1) :
    ∃ e : Equiv.Perm Block, ∀ i,
      pairBit pairRepresentativeLeft pairRepresentativeRight (e i) = pairBit T E i := by
  obtain ⟨a, b, c, d⟩ := linear_pair_cell_sizes ht he hi
  obtain ⟨a', b', c', d'⟩ := linear_pair_cell_sizes
    (T := pairRepresentativeLeft) (E := pairRepresentativeRight)
    (by decide) (by decide) (by decide)
  apply pairCellCards_iff_relabel.mp
  rintro ⟨u, v⟩
  cases u <;> cases v <;> simp only [a, b, c, d, a', b', c', d']

theorem doubled_pair_normalizes {B : Blocks}
    (cap : ∀ i, (B i).card ≤ 12) (cover : L14.CoversPairs B)
    (x x' y y' : Point) (hx : rank B x = 4) (hy : rank B y = 4)
    (hxx' : x ≠ x') (hyy' : y ≠ y')
    (hx' : row B x' = row B x) (hy' : row B y' = row B y)
    (hxy : row B x ≠ row B y) :
    ∃ e : Equiv.Perm Block, ∀ i,
      pairBit pairRepresentativeLeft pairRepresentativeRight (e i) =
        pairBit (row B x) (row B y) i :=
  linear_pair_normalizes hx hy (doubled_rank_four_linear cap cover x x' y y' hx hy hxx' hyy' hx' hy' hxy)

#print axioms pairCellCards_iff_relabel
#print axioms fixes_pair_iff_preserves_cells
#print axioms doubled_pair_normalizes
end CoverForty.Incidence
