import SmallCoreOrbitSearch
import TripleLight
import PencilSixteenContract

/-! Necessary conditions on a sample of exactly twenty physical rank-four points.
Every copy of each specified rank-four row is retained, even when the full low population is larger. -/
namespace CoverForty.TwentySample
open Finset Incidence SmallCore

def commonLoad (M : Prefix) (S : Mask) : ℕ := (M.filter (fun T => S ⊆ T)).card

def TripleFit (M : Prefix) : Prop :=
  ∀ X ∈ M.toFinset, ∀ Y ∈ M.toFinset, ∀ a ∈ X, ∀ b ∈ Y,
    a ≠ b → X.erase a = Y.erase b → (X.erase a).card = 3 →
    (∀ T ∈ M.toFinset, a ∈ T → b ∉ T) ∧
    prefixLoad M a + 2 * commonLoad M (X.erase a) ≤ 8 ∧
    prefixLoad M b + 2 * commonLoad M (X.erase a) ≤ 8

instance (M : Prefix) : Decidable (TripleFit M) := by unfold TripleFit; infer_instance

theorem physical_triple_fit {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {P : Finset Point} (sub : P ⊆ low B) : TripleFit (prefixRows B P) := by
  classical
  have actual {T : Mask} (ht : T ∈ (prefixRows B P).toFinset) : ∃ x ∈ P, row B x = T := by
    simpa only [prefixRows,Multiset.mem_toFinset,Multiset.mem_map,mem_val] using ht
  intro X hx Y hy a ha b hb ab same three
  obtain ⟨x,xp,rx⟩ := actual hx
  obtain ⟨y,yp,ry⟩ := actual hy
  let S := X.erase a
  let K := P.filter (fun z => S ⊆ row B z)
  have eqx : insert a S = X := insert_erase ha
  have eqy : insert b S = Y := by rw [show S = Y.erase b from same,insert_erase hb]
  have distinct : x ≠ y := by
    rintro rfl
    have eq := rx.symm.trans ry
    have ba : b ∈ X := eq.symm ▸ hb
    have : b ∈ Y.erase b := same ▸ (mem_erase.mpr ⟨ab.symm,ba⟩ : b ∈ X.erase a)
    exact (mem_erase.mp this).1 rfl
  have two : 2 ≤ K.card := by
    change 1 < K.card
    rw [one_lt_card]
    refine ⟨x,mem_filter.mpr ⟨xp,rx.symm ▸ erase_subset ..⟩,y,mem_filter.mpr ⟨yp,?_⟩,distinct⟩
    rw [ry,show S = Y.erase b from same]
    exact erase_subset ..
  have pivots (i : Block) (hi : i ∈ S) : K ⊆ B i := fun z hz =>
    (mem_filter.mp ((mem_filter.mp hz).2 hi)).2
  obtain ⟨sep,left,right⟩ := triple_light_column (fun i => (full i).le) cov ab
    (rx.trans eqx.symm) (ry.trans eqy.symm) three pivots two
  have common : commonLoad (prefixRows B P) S = K.card := by
    rw [commonLoad,prefixRows,Multiset.filter_map,Multiset.card_map]
    rfl
  have load (i : Block) : prefixLoad (prefixRows B P) i ≤ (low B ∩ B i).card := by
    have eq : prefixLoad (prefixRows B P) i = (P.filter fun z => i ∈ row B z).card := by
      rw [prefixLoad,prefixRows,Multiset.filter_map,Multiset.card_map]
      rfl
    rw [eq]
    apply card_le_card
    intro z hz
    exact mem_inter.mpr ⟨sub (mem_filter.mp hz).1,(mem_filter.mp (mem_filter.mp hz).2).2⟩
  refine ⟨?_,by change _ + 2 * commonLoad _ S ≤ 8; rw [common]; exact (Nat.add_le_add_right (load a) _).trans left,
    by change _ + 2 * commonLoad _ S ≤ 8; rw [common]; exact (Nat.add_le_add_right (load b) _).trans right⟩
  intro T ht at' bt
  obtain ⟨z,zp,rfl⟩ := actual ht
  exact disjoint_left.mp sep (sub zp) (mem_inter.mpr ⟨(mem_filter.mp at').2,(mem_filter.mp bt).2⟩)

theorem twenty_with_five {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (A : Fin 5 → Mask) (shape : ∀ j, (A j).card = 4) :
    ∃ P ⊆ low B, P.card = 20 ∧ (∀ j x, row B x = A j → x ∈ P) ∧
      PrefixGood (prefixRows B P) ∧ TripleFit (prefixRows B P) := by
  classical
  let fibre := fun j : Fin 5 => univ.filter (fun z => row B z = A j)
  let fixed := univ.biUnion fibre
  have cap (i : Block) := (full i).le
  have bound (j : Fin 5) (_ : j ∈ (univ : Finset (Fin 5))) : (fibre j).card ≤ 2 := by
    by_cases e : (fibre j).Nonempty
    · obtain ⟨z,hz⟩ := e
      have eq := (mem_filter.mp hz).2
      have r : rank B z = 4 := (congrArg Finset.card eq).trans (shape j)
      simpa only [fibre,← eq] using multiplicity_le_two cap cov z r
    · simp [not_nonempty_iff_eq_empty.mp e]
  have count := card_biUnion_le_card_mul (univ : Finset (Fin 5)) fibre 2 bound
  have hfix : fixed.card ≤ 10 := by simpa [fixed] using count
  have inside : fixed ⊆ low B := by
    intro z hz
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(congrArg Finset.card (mem_filter.mp hj).2).trans (shape j)⟩
  obtain ⟨P,keep,sub,size⟩ := exists_subsuperset_card_eq inside (by omega : fixed.card ≤ 20) (population cap cov).1
  exact ⟨P,sub,size,fun j x eq => keep (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ x,eq⟩⟩),
    physical_prefixGood full cov sub,physical_triple_fit full cov sub⟩

#print axioms physical_triple_fit
#print axioms twenty_with_five
end CoverForty.TwentySample
