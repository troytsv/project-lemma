import TwentySampleModel

namespace CoverForty.TwentySample
open Finset Incidence SmallCore BranchPrice

theorem tripleFit_mono {M N : Prefix} (good : TripleFit M) (sub : N ≤ M) : TripleFit N := by
  have support : N.toFinset ⊆ M.toFinset := fun _ h => Multiset.mem_toFinset.mpr
    (Multiset.mem_of_le sub (Multiset.mem_toFinset.mp h))
  intro X hx Y hy a ha b hb ne same three
  obtain ⟨off,lb,rb⟩ := good X (support hx) Y (support hy) a ha b hb ne same three
  have degree (i : Block) : prefixLoad N i ≤ prefixLoad M i :=
    Multiset.card_le_card (Multiset.filter_le_filter _ sub)
  have common : commonLoad N (X.erase a) ≤ commonLoad M (X.erase a) :=
    Multiset.card_le_card (Multiset.filter_le_filter _ sub)
  exact ⟨fun T ht => off T (support ht),by have := degree a; omega,by have := degree b; omega⟩

def fixedPrefix (d : ℕ) (R : Fin 5 → ℕ) : Prefix :=
  let J := ((univ : Finset (Fin 5)).filter (marked d))
  (univ.val.map (fun j : Fin 5 => maskRow (R j))) + J.val.map (fun j => maskRow (R j))

def extra (R : Fin 5 → ℕ) (T : Mask) : Prop := ∀ j, T ≠ maskRow (R j)

theorem mem_fixedPrefix {d : ℕ} {R : Fin 5 → ℕ} {T : Mask}
    (h : T ∈ (fixedPrefix d R).toFinset) : ∃ j, T = maskRow (R j) := by
  simp only [fixedPrefix,Multiset.mem_toFinset,Multiset.mem_add,Multiset.mem_map] at h
  rcases h with ⟨j,_,eq⟩ | ⟨j,_,eq⟩ <;> exact ⟨j,eq.symm⟩

instance (R) (T) : Decidable (extra R T) := by unfold extra; infer_instance

theorem singleton_sample {d : ℕ} (ds : d ∈ ([2,3,4] : List ℕ)) {R : Fin 5 → ℕ}
    (mem : R ∈ layouts d) {M : Prefix} (model : SampleModel d R M) :
    ∃ F : Finset Mask, F.card = 15 - d ∧ M = fixedPrefix d R + F.val ∧
      (∀ T ∈ F, T.card = 4 ∧ extra R T) ∧
      ∀ Q ⊆ F, PrefixGood (fixedPrefix d R + Q.val) ∧ TripleFit (fixedPrefix d R + Q.val) := by
  classical
  let A := fun j => maskRow (R j)
  let F := M.toFinset.filter (extra R)
  have baseCount : ∀ j, (fixedPrefix d R).count (A j) = if marked d j then 2 else 1 := by
    obtain rfl | rfl | rfl := (by simpa using ds : d = 2 ∨ d = 3 ∨ d = 4)
    all_goals exact (by decide +kernel : ∀ r ∈ layouts _, ∀ j,
      (fixedPrefix _ r).count (maskRow (r j)) = if marked _ j then 2 else 1) R mem
  have total : (fixedPrefix d R).card = 5 + d := by
    simp only [fixedPrefix,Multiset.card_add,Multiset.card_map,card_val,card_univ,Fintype.card_fin]
    congr 1
    obtain rfl | rfl | rfl := (by simpa using ds : d = 2 ∨ d = 3 ∨ d = 4)
    all_goals decide +kernel
  obtain ⟨size,good,light,rank,markedCount,single⟩ := model
  have eq : M = fixedPrefix d R + F.val := by
    apply Multiset.ext.mpr
    intro T
    rw [Multiset.count_add]
    by_cases out : extra R T
    · have no : T ∉ fixedPrefix d R := by
        simp only [fixedPrefix,Multiset.mem_add,Multiset.mem_map,mem_val,mem_univ,true_and,not_or]
        exact ⟨fun ⟨j,h⟩ => out j h.symm,fun ⟨j,_,h⟩ => out j h.symm⟩
      rw [Multiset.count_eq_zero.mpr no,zero_add]
      by_cases mt : T ∈ M.toFinset
      · have yes : T ∈ F := mem_filter.mpr ⟨mt,out⟩
        exact (single T mt out).trans (Multiset.count_eq_one_of_mem F.nodup yes).symm
      · have noF : T ∉ F := fun h => mt (mem_filter.mp h).1
        exact (Multiset.count_eq_zero.mpr (fun h => mt (Multiset.mem_toFinset.mpr h))).trans
          ((Multiset.count_eq_zero (s := F.val)).mpr noF).symm
    · obtain ⟨j,eq⟩ := (by simpa only [extra,not_forall,not_not] using out : ∃ j, T = A j)
      have noF : T ∉ F := fun h => out (mem_filter.mp h).2
      rw [(Multiset.count_eq_zero (s := F.val)).mpr noF,add_zero,eq,baseCount]
      exact markedCount j
  have fc : F.card = 15 - d := by
    rw [eq,Multiset.card_add,total] at size
    change 5 + d + F.card = 20 at size
    omega
  refine ⟨F,fc,eq,fun T ht => ⟨rank T (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩,?_⟩
  intro Q hQ
  have sub : fixedPrefix d R + Q.val ≤ M := eq ▸ add_le_add_right (Finset.val_le_iff.mpr hQ) _
  exact ⟨prefixGood_mono good sub,tripleFit_mono light sub⟩

#print axioms singleton_sample
end CoverForty.TwentySample
