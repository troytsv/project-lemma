import TwentySamplePool

namespace CoverForty.TwentySample
open Finset SmallCore Incidence BranchPrice

def firstFour : Fin 5 → ℕ := ![212,263,537,1121,170]

structure LightCut where
  extraRow : Nat
  left : Nat
  right : Nat
  a : Block
  b : Block
  commonRow : Nat

def LightCut.Valid (c : LightCut) (M : Prefix) : Prop :=
  let X := maskRow c.left
  let Y := maskRow c.right
  let S := X.erase c.a
  X ∈ M.toFinset ∧ Y ∈ M.toFinset ∧ c.a ∈ X ∧ c.b ∈ Y ∧ c.a ≠ c.b ∧
    S = Y.erase c.b ∧ S.card = 3 ∧ (if c.commonRow = 0 then
      8 < prefixLoad M c.a + 2 * commonLoad M S else
      maskRow c.commonRow ∈ M.toFinset ∧ c.a ∈ maskRow c.commonRow ∧ c.b ∈ maskRow c.commonRow)

instance (c : LightCut) (M : Prefix) : Decidable (c.Valid M) := by unfold LightCut.Valid; infer_instance

theorem LightCut.excludes {c : LightCut} {M : Prefix} (valid : c.Valid M) : ¬ TripleFit M := by
  intro fit
  obtain ⟨x,y,a,b,ne,e,three,bad⟩ := valid
  obtain ⟨off,left,_⟩ := fit _ x _ y _ a _ b ne e three
  split at bad
  · exact (not_lt_of_ge left) bad
  · exact off _ bad.1 bad.2.1 bad.2.2

private def witnesses : List LightCut :=
  [⟨46,46,170,2,7,0⟩,
   ⟨58,58,170,4,7,0⟩,
   ⟨106,106,170,6,7,0⟩,
   ⟨172,172,170,2,1,0⟩,
   ⟨178,178,170,4,3,0⟩,
   ⟨180,212,180,6,5,0⟩,
   ⟨202,202,170,6,5,0⟩,
   ⟨204,212,204,4,3,0⟩,
   ⟨210,212,210,2,1,0⟩,
   ⟨387,263,387,2,7,0⟩,
   ⟨424,424,170,8,1,263⟩,
   ⟨464,212,464,2,8,0⟩,
   ⟨649,537,649,4,7,0⟩,
   ⟨674,674,170,9,3,537⟩,
   ⟨708,212,708,4,9,0⟩,
   ⟨1162,1162,170,10,5,1121⟩,
   ⟨1172,212,1172,6,10,0⟩,
   ⟨1185,1121,1185,6,7,0⟩]

def badExtras := witnesses.map LightCut.extraRow

private theorem checked : ∀ c ∈ witnesses,
    c.Valid (fixedPrefix 4 firstFour + ({maskRow c.extraRow} : Finset Mask).val) := by decide +kernel

private theorem bad (m : Nat) (hm : m ∈ badExtras) :
    ¬ TripleFit (fixedPrefix 4 firstFour + ({maskRow m} : Finset Mask).val) := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
  exact LightCut.excludes (checked c hc)

theorem excluded_extra {M : Prefix} (model : SampleModel 4 firstFour M) (m : Nat)
    (reject : m ∈ badExtras) : maskRow m ∉ M.toFinset := by
  obtain ⟨F,_,eq,_,good⟩ := singleton_sample (d := 4) (by decide)
    (R := firstFour) (by decide +kernel) model
  have fresh := (show ∀ m ∈ badExtras, maskRow m ∉ fixedPrefix 4 firstFour by decide +kernel) m reject
  intro member
  rw [eq,Multiset.toFinset_add,mem_union] at member
  have inF : maskRow m ∈ F := Multiset.mem_toFinset.mp (member.resolve_left (fun h => fresh (Multiset.mem_toFinset.mp h)))
  exact bad m reject (good {maskRow m} (singleton_subset_iff.mpr inF)).2

/-- Sufficient certificate obligation for the principal exclusion. Only singleton sets of
the exact displayed sizes are needed. The test is evaluated on actual physical multiplicities. -/
theorem no_fifteen_of_singleton_exclusions
    (cut : ∀ d ∈ ([2,3,4] : List ℕ), ∀ R ∈ layouts d, ∀ F : Finset Mask,
      F.card = 15 - d → (∀ T ∈ F, T.card = 4 ∧ extra R T) →
      PrefixGood (fixedPrefix d R + F.val) → TripleFit (fixedPrefix d R + F.val) → False) :
    PublicationSpec.noFifteen := by
  intro h
  obtain ⟨d,ds,R,mem,M,model⟩ := unrestricted_sample h
  obtain ⟨F,card,_,rank,valid⟩ := singleton_sample ds mem model
  obtain ⟨budget,light⟩ := valid F Subset.rfl
  exact cut d ds R mem F card rank budget light

#print axioms excluded_extra
#print axioms no_fifteen_of_singleton_exclusions
end CoverForty.TwentySample
