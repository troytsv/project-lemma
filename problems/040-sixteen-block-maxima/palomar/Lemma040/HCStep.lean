module

public import Lemma040.PLCarry
public import Lemma040.RPDefs
public import Lemma040.HSRates
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Heavy16.Price
open Finset Prefix16
set_option autoImplicit false

/-- Any maximizer of the remaining masks extends the same head.
    Equal weights, even zero, are allowed. -/
theorem add_max {J F : Family} {v : Weight} {S : Mask} (head : Head J F v)
    (fresh : S ∈ J \ F) (greatest : ∀ T ∈ J \ F, v T ≤ v S) :
    Head J (insert S F) v := by
  refine ⟨insert_subset (mem_sdiff.mp fresh).1 head.sub, insert_nonempty _ _, ?_⟩
  intro T ht U hu
  obtain ⟨uj,un⟩ := mem_sdiff.mp hu
  have rest : U ∈ J \ F :=
    mem_sdiff.mpr ⟨uj,fun old => un (mem_insert_of_mem old)⟩
  rcases mem_insert.mp ht with rfl | old
  · exact greatest U rest
  exact head.order T old U rest

/-- A cut pays on the new mask followed by the former list, with no duplicates. -/
theorem prepend_good {R : List Nat} {a : Nat} (ok : Question.legal R)
    (good : Cov.Good R a) : Question.legal (a :: R) := by
  have sz : (cells a).card = 4 := (count_cells a).symm.trans good.1.2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (cells a).card by rw [sz]; decide)
  obtain ⟨low,bit⟩ := mem_cells.mp hi
  refine ⟨⟨List.nodup_cons.mpr ⟨good.2.1,ok.1.1⟩,?_⟩,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact good.1.1
    exact ok.1.2 _ old
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact good.1
    exact ok.2.1 _ old
  intro x hx y hy
  rcases List.mem_cons.mp hx with rfl | h
  · rcases List.mem_cons.mp hy with rfl | k
    · exact ⟨i,low,bit,bit⟩
    exact good.2.2 _ k
  rcases List.mem_cons.mp hy with rfl | k
  · obtain ⟨j,hj,left,right⟩ := good.2.2 _ h
    exact ⟨j,hj,right,left⟩
  exact ok.2.2 _ h _ k

/-- Select in the given eleven, independently of the stored order and labels. -/
theorem extend_head {J F : Family} {v : Weight} {R : List Nat} {e : Equiv.Perm Nat}
    (board : ∀ S ∈ J, S ⊆ range 16) (count : J.card = 11)
    (four : ∀ S ∈ J, S.card = 4) (meet : ∀ S ∈ J, ∀ T ∈ J, (S ∩ T).Nonempty)
    (head : Head J F v) (fx : fixes e) (link : send e F = fam R)
    (ok : Question.legal R) (room : R.length < 11) :
    ∃ S ∈ J \ F, Head J (insert S F) v ∧
      ∃ a, Cov.Good R a ∧ send e (insert S F) = fam (a :: R) := by
  have len := row_length link (distinct ok.1)
  have ne : (J \ F).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset head.sub,count,← len]
    exact Nat.sub_pos_of_lt room
  obtain ⟨S,hs,mx⟩ := exists_max_image _ v ne
  obtain ⟨sj,sf⟩ := mem_sdiff.mp hs
  have nextHead := add_max head hs mx
  have base : send e ((insert S F).erase S) = fam R := by
    rw [erase_insert sf]
    exact link
  obtain ⟨a,_,good,full⟩ := add_mask fx (mem_insert_self S F)
    (board S sj) (four S sj) (fun T ht => meet S sj T (nextHead.sub ht)) base
  exact ⟨S,hs,nextHead,a,good,full⟩

end Heavy16.Price
