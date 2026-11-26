import FiveOrbit

/-! Checking the extension of a catalogue by one line at a time. -/
namespace CoverForty.CoreExtend

open Finset

abbrev Coord := Fin 15
abbrev Lines (n : ℕ) := Fin n → Finset Coord
abbrev Masks (n : ℕ) := Fin n → ℕ

def decodeMask (m : ℕ) : Finset Coord := univ.filter fun i => m.testBit i.val

def decode {n : ℕ} (R : Masks n) : Lines n := fun i => decodeMask (R i)

def complete {n : ℕ} (catalogue : List (Masks n)) : Prop :=
  ∀ L : Lines n, (∀ i, (L i).card = 4) →
    (∀ i j, i ≠ j → (L i ∩ L j).card = 1) →
    ∃ R ∈ catalogue, ∃ σ : Equiv.Perm (Fin n), ∃ τ : Equiv.Perm Coord,
      ∀ i, (L i).map τ.toEmbedding = decode R (σ i)

structure Witness (n : ℕ) where
  extra : ℕ
  target : ℕ
  lines : Fin (n+1) → Fin (n+1)
  coords : Coord → Coord

def extensions {n : ℕ} (R : Masks n) : Finset (Finset Coord) :=
  (univ.powersetCard 4).filter fun x => ∀ i, (decode R i ∩ x).card = 1

def valid {n : ℕ} (R : Masks n) (next : List (Masks (n+1))) (w : Witness n) : Prop :=
  w.target < next.length ∧ Function.Injective w.lines ∧ Function.Injective w.coords ∧
    ∀ i, ((Fin.snoc (α := fun _ => Finset Coord) (decode R) (decodeMask w.extra) i).image w.coords) =
      decode next[w.target]! (w.lines i)

instance {n : ℕ} (R : Masks n) (next : List (Masks (n+1))) (w : Witness n) :
    Decidable (valid R next w) := by
  unfold valid Function.Injective
  infer_instance

abbrev Table (n : ℕ) := List (Masks n × List (Witness n))

def validTable {n : ℕ} (next : List (Masks (n+1))) (table : Table n) : Prop :=
  ∀ pair ∈ table,
    extensions pair.1 = (pair.2.map fun w => decodeMask w.extra).toFinset ∧
    ∀ w ∈ pair.2, valid pair.1 next w

instance {n : ℕ} (next : List (Masks (n+1))) (table : Table n) :
    Decidable (validTable next table) := by
  unfold validTable
  infer_instance

private theorem witness_relabel {n : ℕ} {R : Masks n}
    {next : List (Masks (n+1))} {w : Witness n} (hw : valid R next w) :
    ∃ S ∈ next, ∃ σ : Equiv.Perm (Fin (n+1)), ∃ τ : Equiv.Perm Coord, ∀ i,
      (Fin.snoc (α := fun _ => Finset Coord) (decode R) (decodeMask w.extra) i).map τ.toEmbedding =
        decode S (σ i) := by
  obtain ⟨idx,line,coord,matchRow⟩ := hw
  let σ := Equiv.ofBijective w.lines (Finite.injective_iff_bijective.mp line)
  let τ := Equiv.ofBijective w.coords (Finite.injective_iff_bijective.mp coord)
  refine ⟨next[w.target],List.getElem_mem idx,σ,τ,fun i => ?_⟩
  rw [map_eq_image]
  change (Fin.snoc (α := fun _ => Finset Coord) (decode R) (decodeMask w.extra) i).image w.coords =
    decode next[w.target] (w.lines i)
  simpa only [getElem!_pos, idx] using matchRow i

private noncomputable def addLast {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (Fin.snoc (α := fun _ => Fin (n+1)) (fun i => (σ i).castSucc) (Fin.last n))
    (Finite.injective_iff_bijective.mp (by
      intro i j he
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · rfl
      · rw [Fin.snoc_last,Fin.snoc_castSucc] at he
        have v := congrArg Fin.val he
        simp at v
        omega
      · rw [Fin.snoc_last,Fin.snoc_castSucc] at he
        have v := congrArg Fin.val he
        simp at v
        omega
      · rw [Fin.snoc_castSucc,Fin.snoc_castSucc] at he
        exact congrArg Fin.castSucc (σ.injective (Fin.castSucc_injective _ he))))

@[simp] private theorem addLast_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    addLast σ i.castSucc = (σ i).castSucc := by
  simp [addLast]

@[simp] private theorem addLast_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    addLast σ (Fin.last n) = Fin.last n := by
  simp [addLast]

theorem extend_complete {n : ℕ} {prev : List (Masks n)} {next : List (Masks (n+1))}
    {table : Table n} (earlier : complete prev) (inputs : table.map Prod.fst = prev)
    (checked : validTable next table) : complete next := by
  intro L size linear
  let P : Lines n := fun i => L i.castSucc
  obtain ⟨R,hR,σ,τ,h⟩ := earlier P
    (fun i => size i.castSucc) (fun i j ne => linear _ _ (fun e => ne (Fin.castSucc_injective _ e)))
  let x := (L (Fin.last n)).map τ.toEmbedding
  have ok : x ∈ extensions R := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [x,size]⟩,?_⟩
    intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [← h j]
    change ((L j.castSucc).map τ.toEmbedding ∩ (L (Fin.last n)).map τ.toEmbedding).card = 1
    rw [← map_inter, card_map]
    exact linear _ _ (Fin.castSucc_ne_last _)
  rw [← inputs] at hR
  obtain ⟨⟨S,ws⟩,hentry,e⟩ := List.mem_map.mp hR
  change S = R at e
  subst S
  obtain ⟨coverage,validity⟩ := checked _ hentry
  rw [coverage,List.mem_toFinset] at ok
  obtain ⟨w,hw,rowEq⟩ := List.mem_map.mp ok
  obtain ⟨T,hT,σ',τ',h'⟩ := witness_relabel (validity _ hw)
  refine ⟨T,hT,(addLast σ).trans σ',τ.trans τ',fun i => ?_⟩
  have composed : (L i).map τ.toEmbedding =
      Fin.snoc (α := fun _ => Finset Coord) (decode R) (decodeMask w.extra) (addLast σ i) := by
    induction i using Fin.lastCases
    · simpa using rowEq.symm
    · simpa [P] using h _
  rw [show (τ.trans τ').toEmbedding = τ.toEmbedding.trans τ'.toEmbedding from rfl, ← map_map, composed]
  exact h' _

#print axioms extend_complete

end CoverForty.CoreExtend
