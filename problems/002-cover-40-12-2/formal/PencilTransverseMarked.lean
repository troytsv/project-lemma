import PencilInjectiveMarked
import PencilTransverseExclusion

/-! Each remaining marked pencil has one doubled word crossing its four rays. -/
namespace CoverForty.CoreExtend
open Finset Incidence PencilRows FiveOrbit

def transverseLayout (kind : Fin 3) : Masks 5 :=
  ![![15,1170,113,897,7169], ![15,113,897,1170,7169], ![113,897,1170,7169,15]] kind

private def rayAt (kind : Fin 3) : Fin 4 → Fin 5 :=
  ![![0,2,3,4], ![0,1,2,4], ![4,0,1,3]] kind

private def wordAt (kind : Fin 3) : Fin 5 := ![1,3,2] kind

private def markedAt (kind : Fin 3) (i : Fin 5) : Prop :=
  if kind = 0 then i.val < 2 else if kind = 1 then 2 ≤ i.val else i ≠ 4

private instance {kind : Fin 3} : DecidablePred (markedAt kind) := fun i => by
  unfold markedAt
  infer_instance

def remainingMixed (three : Bool) : List (Masks 5) :=
  (survivingMixed three).erase (transverseLayout (if three then 1 else 0))

def remainingFour : List (Masks 5) :=
  survivingFour.erase (transverseLayout 2)

theorem remainingMixed_length : ∀ three, (remainingMixed three).length = 6 := by decide +kernel
theorem remainingFour_length : remainingFour.length = 4 := by decide +kernel

private theorem transverse_marked_geometry {B : Blocks} (kind : Fin 3)
    (τ : Equiv.Perm Block) (p : Fin 5 → Point)
    (align : ∀ i, row (relabel B τ) (p i) = decode (transverseLayout kind) i)
    (marked : ∀ i, row B (p i) ∈ ElevenCore.doubledTypes B ↔ markedAt kind i)
    (count : (ElevenCore.doubledTypes B).card = kind.val + 2) :
    let D := relabel B τ
    (∃ anch : Fin 4 → Point, ∀ j, row D (anch j) = ray j) ∧ TransverseOnly D := by
  classical
  dsimp only
  let D := relabel B τ
  let I := (univ : Finset (Fin 5)).filter (markedAt kind)
  have eqD : (I.image fun i => decode (transverseLayout kind) i) =
      ElevenCore.doubledTypes D := by
    have markedOccurs (i : Fin 5) (col : markedAt kind i) :
        decode (transverseLayout kind) i ∈ ElevenCore.doubledTypes D := by
      obtain ⟨h4,x,y,ne,rx,ry⟩ := ElevenCore.mem_doubledTypes.mp ((marked i).mpr col)
      have transport (z : Point) (h : row B z = row B (p i)) :
          row D z = decode (transverseLayout kind) i := by
        rw [show row D z = _ from relabel_row B τ z,h,← relabel_row,align]
      have rank4 := congrArg Finset.card (align i)
      rw [relabel_row,card_map,h4] at rank4
      exact ElevenCore.mem_doubledTypes.mpr ⟨rank4.symm,x,y,ne,transport _ rx,transport _ ry⟩
    apply eq_of_subset_of_card_le
    · intro T ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact markedOccurs i (mem_filter.mp hi).2
    · have ci : I.card = kind.val + 2 :=
        (by decide +kernel : ∀ k : Fin 3, ((univ : Finset (Fin 5)).filter (markedAt k)).card = k.val + 2) kind
      have inj : Function.Injective (decode (transverseLayout kind)) :=
        (by decide +kernel : ∀ k : Fin 3, Function.Injective (decode (transverseLayout k))) kind
      rw [card_image_of_injective _ inj,ci,relabel_doubled_card,count]
  refine ⟨⟨fun j => p (rayAt kind j),fun j => (align _).trans ?_⟩,?_,?_⟩
  · exact (by decide +kernel : ∀ (k : Fin 3) (j : Fin 4),
      decode (transverseLayout k) (rayAt k j) = ray j) kind j
  · have layout : decode (transverseLayout kind) (wordAt kind) = wordRow (fun _ => 0) :=
      (by decide +kernel : ∀ k : Fin 3,
        decode (transverseLayout k) (wordAt k) = wordRow (fun _ => 0)) kind
    change wordRow (fun _ => 0) ∈ ElevenCore.doubledTypes D
    rw [← layout,← eqD]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,
      (by decide +kernel : ∀ k : Fin 3, markedAt k (wordAt k)) kind⟩)
  · intro T ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp (eqD.symm ▸ ht)
    exact (by decide +kernel : ∀ (k : Fin 3) (i : Fin 5),
      decode (transverseLayout k) i = wordRow (fun _ => 0) ∨
        ∃ j : Fin 4, decode (transverseLayout k) i = ray j) kind i

private theorem exclude_transverse_layout
    {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (kind : Fin 3) (τ : Equiv.Perm Block) (p : Fin 5 → Point)
    (align : ∀ i, row (relabel B τ) (p i) = decode (transverseLayout kind) i)
    (marked : ∀ i, row B (p i) ∈ ElevenCore.doubledTypes B ↔ markedAt kind i)
    (count : (ElevenCore.doubledTypes B).card = kind.val + 2) : False := by
  obtain ⟨⟨anch,ar⟩,markers⟩ := transverse_marked_geometry kind τ p align marked count
  exact no_transverse_pencil (fun i => full (τ.symm i)) (relabel_cov cov τ) anch ar markers

theorem sixteen_marked_layouts
    {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B) :
    ((ElevenCore.doubledTypes B).card = 2 ∧ ∃ R ∈ remainingMixed false, ∃ τ,
        Nonempty (MixedFiveMark B 2 R τ)) ∨
    ((ElevenCore.doubledTypes B).card = 3 ∧ ∃ R ∈ remainingMixed true, ∃ τ,
        Nonempty (MixedFiveMark B 3 R τ)) ∨
    ((ElevenCore.doubledTypes B).card = 4 ∧ ∃ R ∈ remainingFour, ∃ τ : Equiv.Perm Block,
        ∃ p : Fin 5 ↪ Point, (∀ i, row (relabel B τ) (p i) = decode R i) ∧
          ∀ i, row B (p i) ∈ ElevenCore.doubledTypes B ↔ i ≠ 4) := by
  rcases nineteen_marked_layouts full cov with ⟨h,R,mem,τ,⟨mark⟩⟩ |
      ⟨h,R,mem,τ,⟨mark⟩⟩ | ⟨h,R,mem,τ,p,align,colors⟩
  · refine Or.inl ⟨h,R,(List.mem_erase_of_ne ?_).mpr mem,τ,⟨mark⟩⟩
    rintro rfl
    exact exclude_transverse_layout full cov 0 τ mark.p
      (fun i => (relabel_row B τ _).trans (mark.align i)) mark.doubled h
  · refine Or.inr (Or.inl ⟨h,R,(List.mem_erase_of_ne ?_).mpr mem,τ,⟨mark⟩⟩)
    rintro rfl
    exact exclude_transverse_layout full cov 1 τ mark.p
      (fun i => (relabel_row B τ _).trans (mark.align i)) mark.doubled h
  · refine Or.inr (Or.inr ⟨h,R,(List.mem_erase_of_ne ?_).mpr mem,τ,p,align,colors⟩)
    rintro rfl
    exact exclude_transverse_layout full cov 2 τ p align colors h

#print axioms sixteen_marked_layouts
end CoverForty.CoreExtend
