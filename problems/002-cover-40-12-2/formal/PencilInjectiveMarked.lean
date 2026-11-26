import MarkedCases
import PencilMarked
import PencilEightCenters

/-! Transport the physical four-ray exclusion to the mixed marked catalogues. -/
namespace CoverForty.CoreExtend
open Finset Incidence PencilRows FiveOrbit

/-- The pencil rows include every doubled type in either marking. -/
def injectivePencilLayout (three : Bool) : Masks 5 :=
  if three then ![15,1170,113,897,7169] else ![15,113,897,1170,7169]

private def pencilRayIndex (three : Bool) : Fin 4 → Fin 5 :=
  if three then ![0,2,3,4] else ![0,1,2,4]

def survivingMixed (three : Bool) : List (Masks 5) :=
  eightReps.erase (injectivePencilLayout three)

theorem survivingMixed_length : ∀ three, (survivingMixed three).length = 7 := by decide +kernel

/-- The normalized exterior low rows are all singleton types. -/
theorem mixed_pencil_injective {B : Blocks} (three : Bool) (τ : Equiv.Perm Block)
    (mark : MixedFiveMark B (if three then 3 else 2) (injectivePencilLayout three) τ) :
    let D := relabel B τ
    Set.InjOn (row D) (outsideLow D : Set Point) := by
  dsimp only
  intro x hx y _ eq
  by_contra ne
  let D := relabel B τ
  have orig := Finset.map_injective τ.toEmbedding ((relabel_row B τ x).symm.trans
    (eq.trans (relabel_row B τ y)))
  have out : x ∉ D 0 := (mem_sdiff.mp hx).2
  have rankX : (row B x).card = 4 := by
    have rankD : (row D x).card = 4 := (mem_filter.mp (mem_sdiff.mp hx).1).2
    rwa [show row D x = _ from relabel_row B τ x,card_map] at rankD
  have dbl : row B x ∈ ElevenCore.doubledTypes B :=
    ElevenCore.mem_doubledTypes.mpr ⟨rankX,x,y,ne,rfl,orig.symm⟩
  obtain ⟨i,marked,eqi⟩ := mark.all_doubled _ dbl
  have center := (by decide +kernel : ∀ b : Bool, ∀ i : Fin 5,
    mixedDoubled (if b then 3 else 2) i → (0 : Block) ∈ decode (injectivePencilLayout b) i)
    three i marked
  apply out
  apply (mem_filter.mp (show (0 : Block) ∈ row D x from ?_)).2
  rw [show row D x = _ from relabel_row B τ x,← eqi,mark.align]
  exact center

theorem mixed_pencil_anchors {B : Blocks} (three : Bool) (τ : Equiv.Perm Block)
    (mark : MixedFiveMark B (if three then 3 else 2) (injectivePencilLayout three) τ) :
    ∃ anch : Fin 4 → Point, ∀ j, row (relabel B τ) (anch j) = ray j := by
  refine ⟨fun j => mark.p (pencilRayIndex three j),fun j => ?_⟩
  rw [relabel_row,mark.align]
  exact (by decide +kernel : ∀ b : Bool, ∀ j : Fin 4,
    decode (injectivePencilLayout b) (pencilRayIndex b j) = ray j) three j

/-- A physical pencil obstruction excludes the two mixed layouts in one step. -/
theorem mixed_survives_injective_pencil
    (noPencil : ∀ {D : Blocks}, (∀ i, (D i).card = 12) → L14.CoversPairs D →
      ∀ anch : Fin 4 → Point, (∀ j, row D (anch j) = ray j) →
      Set.InjOn (row D) (outsideLow D : Set Point) → False)
    {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (three : Bool) (R : Masks 5) (rep : R ∈ eightReps) (τ : Equiv.Perm Block)
    (mark : MixedFiveMark B (if three then 3 else 2) R τ) : R ∈ survivingMixed three := by
  apply (List.mem_erase_of_ne _).mpr rep
  rintro rfl
  obtain ⟨anch,ar⟩ := mixed_pencil_anchors three τ mark
  exact noPencil (fun i => full (τ.symm i)) (relabel_cov cov τ) anch ar
    (mixed_pencil_injective three τ mark)

theorem nineteen_marked_layouts
    {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B) :
    ((ElevenCore.doubledTypes B).card = 2 ∧ ∃ R ∈ survivingMixed false, ∃ τ,
        Nonempty (MixedFiveMark B 2 R τ)) ∨
    ((ElevenCore.doubledTypes B).card = 3 ∧ ∃ R ∈ survivingMixed true, ∃ τ,
        Nonempty (MixedFiveMark B 3 R τ)) ∨
    ((ElevenCore.doubledTypes B).card = 4 ∧ ∃ R ∈ survivingFour, ∃ τ : Equiv.Perm Block,
        ∃ p : Fin 5 ↪ Point, (∀ i, row (relabel B τ) (p i) = decode R i) ∧
          ∀ i, row B (p i) ∈ ElevenCore.doubledTypes B ↔ i ≠ 4) := by
  rcases marked_cases full cov with ⟨h,R,mem,τ,⟨mark⟩⟩ | ⟨h,R,mem,τ,⟨mark⟩⟩ | ⟨h,-⟩
  · exact Or.inl ⟨h,R,mixed_survives_injective_pencil no_injective_pencil full cov false R mem τ mark,τ,⟨mark⟩⟩
  · exact Or.inr (Or.inl ⟨h,R,mixed_survives_injective_pencil no_injective_pencil full cov true R mem τ mark,τ,⟨mark⟩⟩)
  · exact Or.inr (Or.inr ⟨h,exact_four_survivors full cov h⟩)

#print axioms mixed_pencil_injective
#print axioms nineteen_marked_layouts
end CoverForty.CoreExtend
