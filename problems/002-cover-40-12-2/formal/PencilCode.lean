import PencilWordFamily
import PencilBinarySplit

namespace CoverForty.PencilRows
open Finset Incidence

def codeRow (edge : Fin 4 × Bool ↪ Block) (w : PencilBinary.Word) :=
  univ.image fun i => edge (i,w i)

theorem realize_center_codes {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots) (d4 : (ElevenCore.doubledTypes B).card = 4)
    (edge : Fin 4 × Bool ↪ Block)
    (meets : ∀ x ∈ outsideLow B, ∀ i, ∃ b, edge (i,b) ∈ row B x) :
    ∃ W : Finset PencilBinary.Word, 8 ≤ W.card ∧ ∀ w ∈ W,
      ∃ x ∈ outsideLow B, row B x = codeRow edge w := by
  classical
  let S := outsideLow B
  have enough : 8 ≤ S.card := (physical_words (fun i => (full i).le) cov
    (fun j => slots (j,false)) (fun j => r j false)).1
  have hits (x : ↥S) (i : Fin 4) := meets x.val x.property i
  choose word hit using hits
  have repr (x : ↥S) : row B x.val = codeRow edge (word x) := by
    have sub : codeRow edge (word x) ⊆ row B x.val := by
      intro b hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact hit x i
    have inj : Function.Injective (fun i => edge (i,word x i)) := fun _ _ e => congrArg Prod.fst (edge.injective e)
    apply (eq_of_subset_of_card_le sub ?_).symm
    have size : (row B x.val).card = 4 := (mem_filter.mp (mem_sdiff.mp x.property).1).2
    rw [codeRow,card_image_of_injective _ inj,size]
    decide
  have inj : Function.Injective word := by
    intro x y same
    exact Subtype.ext (physical_word_distinct r d4 x.property ((repr x).trans
      ((congrArg (codeRow edge) same).trans (repr y).symm)))
  refine ⟨univ.image word,?_,?_⟩
  · simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_coe] using enough
  · intro w hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    exact ⟨x.val,x.property,repr x⟩

def observed (edge : Fin 4 × Bool ↪ Block) (B : Blocks) (x : Point) (i : Fin 4) : Option Bool :=
  if x ∈ B (edge (i,false)) then some false else if x ∈ B (edge (i,true)) then some true else none

theorem observed_sound {edge : Fin 4 × Bool ↪ Block} {B : Blocks} {x : Point} {i : Fin 4} {b : Bool}
    (h : observed edge B x i = some b) : x ∈ B (edge (i,b)) := by
  unfold observed at h
  split at h
  · cases h; assumption
  · split at h
    · cases h; assumption
    · contradiction

theorem observed_complete {edge : Fin 4 × Bool ↪ Block} {B : Blocks} {x : Point} {i : Fin 4} {b : Bool}
    (unique : ¬(x ∈ B (edge (i,false)) ∧ x ∈ B (edge (i,true))))
    (h : x ∈ B (edge (i,b))) : observed edge B x i = some b := by
  cases b with
  | false => simp [observed,h]
  | true => simp [observed,show x ∉ B (edge (i,false)) from fun a => unique ⟨a,h⟩,h]

/-- The two remaining coordinates indicate the two spare groups. A defensive
partial projection records neither symbol when the point misses both. -/
theorem no_center_codes {B : Blocks} (cov : L14.CoversPairs B) (E : Fin 4 × Bool ↪ Block)
    (W : Finset PencilBinary.Word) (eight : 8 ≤ W.card)
    (represented : ∀ w ∈ W, ∃ x ∈ outsideLow B, row B x = codeRow E w)
    (S T : Finset Point) (tenS : 10 ≤ S.card) (tenT : 10 ≤ T.card)
    (sCap : ∀ b, (S ∩ B (E (2,b))).card ≤ 9) (tCap : ∀ b, (T ∩ B (E (0,b))).card ≤ 9)
    (sAvoid : ∀ z ∈ S, ∀ (i : Fin 4), i.val < 2 → ∀ b, z ∉ B (E (i,b)))
    (tAvoid : ∀ z ∈ T, ∀ (i : Fin 4), 2 ≤ i.val → ∀ b, z ∉ B (E (i,b)))
    (unq : ∀ z ∈ S ∪ T, ∀ i, ¬(z ∈ B (E (i,false)) ∧ z ∈ B (E (i,true)))) : False := by
  let U := observed E B
  have cap (V : Finset Point) (i : Fin 4) (b : Bool) :
      (V.filter fun x => U x i = some b).card ≤ (V ∩ B (E (i,b))).card := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_filter.mp hx).1,observed_sound (mem_filter.mp hx).2⟩
  have common (w : PencilBinary.Word) (hw : w ∈ W) (z : Point) : ∃ i, z ∈ B (E (i,w i)) := by
    obtain ⟨x,_,hx⟩ := represented w hw
    obtain ⟨k,hk⟩ := card_pos.mp (positive_hits cov x z)
    have left := (mem_inter.mp hk).1
    have right := (mem_inter.mp hk).2
    rw [hx] at left
    obtain ⟨i,_,e⟩ := mem_image.mp left
    exact ⟨i,e.symm ▸ (mem_filter.mp right).2⟩
  apply PencilBinary.split_spare_partial_impossible W eight S T (fun z => (U z 2,U z 3))
    (fun z => (U z 0,U z 1)) tenS tenT
    (fun b => (cap S 2 b).trans (sCap b)) (fun b => (cap T 0 b).trans (tCap b))
  · intro w hw z hz
    obtain ⟨i,hi⟩ := common w hw z
    have late : 2 ≤ i.val := Nat.le_of_not_gt (fun h => sAvoid z hz i h _ hi)
    have pick : i = 2 ∨ i = 3 := by omega
    have ok := observed_complete (unq z (mem_union_left _ hz) i) hi
    rcases pick with rfl | rfl
    · exact Or.inl ok
    · exact Or.inr ok
  · intro w hw z hz
    obtain ⟨i,hi⟩ := common w hw z
    have early : i.val < 2 := Nat.lt_of_not_ge (fun h => tAvoid z hz i h _ hi)
    have pick : i = 0 ∨ i = 1 := by omega
    have ok := observed_complete (unq z (mem_union_right _ hz) i) hi
    rcases pick with rfl | rfl
    · exact Or.inl ok
    · exact Or.inr ok

#print axioms no_center_codes
end CoverForty.PencilRows
