import CanonicalOrder
import Prefix
import ShortWalk
import CycleBridge
import Mathlib.Tactic.FinCases

namespace Design16.NormalizedPath

open Finset LeePrefix ShortWalk

private structure Path (P : ℕ → Block) (n : ℕ) (closed : Bool) : Prop where
  size : ∀ i < n, (P i).card = 6
  distinct : ∀ i j, i < j → j < n → P i ≠ P j
  adjacent : ∀ i j, i < j → j < n →
    (Disjoint (P i) (P j) ↔ i + 1 = j ∨ (closed = true ∧ i = 0 ∧ j + 1 = n))
  overlaps : ∀ i j, i < j → j < n →
    (P i ∩ P j).card = 0 ∨ (P i ∩ P j).card = 2 ∨ (P i ∩ P j).card = 3
  triple : ∀ i j k, i < k → j < k → k < n → i ≠ j →
    (P i ∩ P j ∩ P k).card ≤ 2

private def Ordered (P : ℕ → Block) (n : ℕ) : Prop :=
  ∀ k < n, ∀ i j : Fin 15, i < j → (∀ t < k, i ∈ P t ↔ j ∈ P t) →
    j ∈ P k → i ∈ P k

private def atNat {n : ℕ} (P : Fin n → Block) (i : ℕ) : Block :=
  if hi : i < n then P ⟨i, hi⟩ else ∅

private theorem atNat_eq {n : ℕ} {P : Fin n → Block} {i : ℕ} (hi : i < n) :
    atNat P i = P ⟨i, hi⟩ := by simp [atNat, hi]

private theorem rename_mem (e : Equiv.Perm (Fin 15)) (B : Block) (i : Fin 15) :
    i ∈ B.map e.symm.toEmbedding ↔ e i ∈ B := by
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := mem_map.mp h
    have h' : j = e i := by
      simpa using congrArg e h
    rwa [← h']
  · intro h
    exact mem_map.mpr ⟨e i,h,by simp⟩

private theorem ordered_rename {n : ℕ} (P : Fin n → Block) :
    ∃ e : Equiv.Perm (Fin 15),
      Ordered (atNat (fun i => (P i).map e.symm.toEmbedding)) n := by
  obtain ⟨e,he⟩ := CanonicalOrder.exists_prefix_order P
  refine ⟨e, fun k hk i j hij hprefix hj => ?_⟩
  rw [atNat_eq hk, rename_mem] at hj ⊢
  refine he hij (k := ⟨k,hk⟩) (fun t ht => ?_) hj
  have h := hprefix t.val ht
  simpa only [atNat_eq t.isLt, rename_mem] using h

private theorem path_transport {n : ℕ} (P : Fin n → Block) (e : Equiv.Perm (Fin 15))
    (closed : Bool) (hinj : Function.Injective P) (hsize : ∀ i, (P i).card = 6)
    (hadj : ∀ i j : Fin n, i < j →
      (Disjoint (P i) (P j) ↔ i.val + 1 = j.val ∨
        (closed = true ∧ i.val = 0 ∧ j.val + 1 = n)))
    (hpair : ∀ i j, i ≠ j →
      (P i ∩ P j).card = 0 ∨ (P i ∩ P j).card = 2 ∨ (P i ∩ P j).card = 3)
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (P i ∩ P j ∩ P k).card ≤ 2) :
    Path (atNat (fun i => (P i).map e.symm.toEmbedding)) n closed := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [atNat_eq hi, card_map]
    exact hsize _
  · intro i j hij hj equal
    have hi := hij.trans hj
    rw [atNat_eq hi, atNat_eq hj] at equal
    exact (Nat.ne_of_lt hij) (congrArg Fin.val (hinj (map_injective _ equal)))
  · intro i j hij hj
    have hi := hij.trans hj
    rw [atNat_eq hi, atNat_eq hj, disjoint_map]
    exact hadj ⟨i,hi⟩ ⟨j,hj⟩ hij
  · intro i j hij hj
    have hi := hij.trans hj
    rw [atNat_eq hi, atNat_eq hj, ← map_inter, card_map]
    exact hpair ⟨i,hi⟩ ⟨j,hj⟩ (Fin.ne_of_lt hij)
  · intro i j k hik hjk hk hij
    have hi := hik.trans hk
    have hj := hjk.trans hk
    rw [atNat_eq hi, atNat_eq hj, atNat_eq hk, ← map_inter, ← map_inter, card_map]
    exact htriple ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
      (fun eq => hij (congrArg Fin.val eq)) (Fin.ne_of_lt hik) (Fin.ne_of_lt hjk)

private def initialBlocks (P : ℕ → Block) (k : ℕ) : List Block := (List.range k).map P

private theorem mem_prefix {P : ℕ → Block} {k : ℕ} {a : Block} :
    a ∈ initialBlocks P k ↔ ∃ i < k, P i = a := by
  simp [initialBlocks, List.mem_map]

private theorem step {P : ℕ → Block} {n : ℕ} {closed : Bool}
    (h : Path P n closed) (ord : Ordered P n) (ha : P 0 = A)
    {k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    P k ∈ choices (initialBlocks P k) (P (k-2)) (P (k-1)) := by
  have hpl : Disjoint (P (k-2)) (P (k-1)) :=
    (h.adjacent _ _ (by omega) (by omega)).2 (Or.inl (by omega))
  have hlb : Disjoint (P (k-1)) (P k) :=
    (h.adjacent _ _ (by omega) hkn).2 (Or.inl (by omega))
  obtain ⟨form, overlap⟩ := CycleBridge.nextBlock (h.size _ (by omega))
    (h.size _ (by omega)) (h.size _ hkn) hpl hlb (h.overlaps _ _ (by omega) hkn)
  apply candidate_mem _ _ _ _ form overlap
  apply acceptable_of
  · rintro hm
    obtain ⟨i,hi,he⟩ := mem_prefix.mp hm
    exact h.distinct i k hi hkn he
  · intro a hm
    obtain ⟨i,hi,rfl⟩ := mem_prefix.mp hm
    by_cases hlast : i = k-1
    · exact Or.inl (by rw [hlast])
    rcases h.overlaps i k hi hkn with hzero | htwo | hthree
    · have hd : Disjoint (P i) (P k) :=
        disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hzero)
      rcases (h.adjacent i k hi hkn).1 hd with hc | ⟨_,h0,_⟩
      · exact False.elim (hlast (by omega))
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [h0,ha],hd⟩))
    · exact Or.inr (Or.inl htwo)
    · exact Or.inr (Or.inr (Or.inl hthree))
  · intro a ha' c hc'
    obtain ⟨i,hi,rfl⟩ := mem_prefix.mp ha'
    obtain ⟨j,hj,rfl⟩ := mem_prefix.mp hc'
    by_cases hij : i = j
    · exact Or.inl (by rw [hij])
    · exact Or.inr (h.triple i j k hi hj hkn hij)
  · intro i _ j _ hij hh hj
    apply ord k hkn i j hij _ hj
    intro t ht
    have hmem : P t ∈ initialBlocks P k := mem_prefix.mpr ⟨t,ht,rfl⟩
    have hbits := List.all_eq_true.mp hh (P t) hmem
    exact of_decide_eq_true hbits

private theorem first_two {P : ℕ → Block} {n : ℕ} {closed : Bool}
    (h : Path P n closed) (ord : Ordered P n) (hn : 3 ≤ n) :
    P 0 = A ∧ P 1 = B := by
  have ha : P 0 = A := first_anchor _ (h.size _ (by omega))
    (fun i j hij hj => ord 0 (by omega) i j hij (fun t ht => by omega) hj)
  refine ⟨ha, second_anchor _ (h.size _ (by omega)) ?_ ?_⟩
  · rw [← ha]
    exact (h.adjacent 0 1 (by decide) (by omega)).2 (Or.inl rfl)
  · intro i j hij hpre hj
    apply ord 1 (by omega) i j hij _ hj
    intro t ht
    have ht0 : t = 0 := by omega
    simpa [ht0,ha] using hpre

private theorem first_three {P : ℕ → Block} {n : ℕ} {closed : Bool}
    (h : Path P n closed) (ord : Ordered P n) (hn : 3 ≤ n) :
    P 0 = A ∧ P 1 = B ∧ P 2 = C := by
  obtain ⟨ha,hb⟩ := first_two h ord hn
  have hc := step h ord ha (k := 2) (by decide) (by omega)
  have hl : initialBlocks P 2 = [A,B] := by simp [initialBlocks, List.range_succ, ha, hb]
  rw [hl] at hc
  change P 2 ∈ choices [A,B] (P 0) (P 1) at hc
  rw [ha,hb,extendTwo] at hc
  exact ⟨ha,hb,mem_singleton.mp hc⟩

private theorem first_four {P : ℕ → Block} {n : ℕ} {closed : Bool}
    (h : Path P n closed) (ord : Ordered P n) (hn : 4 ≤ n) :
    P 0 = A ∧ P 1 = B ∧ P 2 = C ∧ P 3 = D := by
  obtain ⟨ha,hb,hc⟩ := first_three h ord (by omega)
  have hd := step h ord ha (k := 3) (by decide) (by omega)
  have hl : initialBlocks P 3 = [A,B,C] := by simp [initialBlocks, List.range_succ, ha, hb, hc]
  rw [hl] at hd
  change P 3 ∈ choices [A,B,C] (P 1) (P 2) at hd
  rw [hb,hc,extendThree] at hd
  exact ⟨ha,hb,hc,mem_singleton.mp hd⟩

private theorem first_six {P : ℕ → Block} {n : ℕ} {closed : Bool}
    (h : Path P n closed) (ord : Ordered P n) (hn : 6 ≤ n) :
    P 0 = A ∧ P 1 = B ∧ P 2 = C ∧ P 3 = D ∧ P 4 = E ∧ P 5 = F := by
  obtain ⟨ha,hb,hc,hd⟩ := first_four h ord (by omega)
  have he := step h ord ha (k := 4) (by decide) (by omega)
  have hl : initialBlocks P 4 = [A,B,C,D] := by simp [initialBlocks, List.range_succ, ha, hb, hc, hd]
  rw [hl] at he
  change P 4 ∈ choices [A,B,C,D] (P 2) (P 3) at he
  rw [hc,hd,extendFour,mem_insert,mem_singleton] at he
  have he' : P 4 = E := he.resolve_right (fun heclose => by
    have hdisj : Disjoint A closeFive := by decide
    rw [← ha, ← heclose] at hdisj
    have contradiction := (h.adjacent 0 4 (by decide) (by omega)).1 hdisj
    omega)
  have hf := step h ord ha (k := 5) (by decide) (by omega)
  have hl' : initialBlocks P 5 = [A,B,C,D,E] := by simp [initialBlocks, List.range_succ, ha, hb, hc, hd, he']
  rw [hl'] at hf
  change P 5 ∈ choices [A,B,C,D,E] (P 3) (P 4) at hf
  rw [hd,he',extendFive] at hf
  exact ⟨ha,hb,hc,hd,he',mem_singleton.mp hf⟩

private theorem first_seven {P : ℕ → Block} {n : ℕ} {closed : Bool}
    (h : Path P n closed) (ord : Ordered P n) (hn : 7 ≤ n) :
    P 0 = A ∧ P 1 = B ∧ P 2 = C ∧ P 3 = D ∧ P 4 = E ∧ P 5 = F ∧ P 6 = G := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := first_six h ord (by omega)
  have hg := step h ord ha (k := 6) (by decide) (by omega)
  have hl : initialBlocks P 6 = [A,B,C,D,E,F] := by simp [initialBlocks, List.range_succ, ha, hb, hc, hd, he, hf]
  rw [hl] at hg
  change P 6 ∈ choices [A,B,C,D,E,F] (P 4) (P 5) at hg
  rw [he,hf,extendSix] at hg
  exact ⟨ha,hb,hc,hd,he,hf,mem_singleton.mp hg⟩

private theorem closing_edge {P : ℕ → Block} {n j : ℕ}
    (h : Path P n true) (hj : 0 < j) (hlen : j + 1 = n) : Disjoint (P 0) (P j) :=
  (h.adjacent 0 j hj (by omega)).2 (Or.inr ⟨rfl,rfl,hlen⟩)

/-- A closed physical disjointness walk with at most seven distinct vertices has length five. -/
theorem closed_length_five {n : ℕ} (hn : 3 ≤ n) (hb : n ≤ 7) (P : Fin n → Block)
    (hinj : Function.Injective P) (hsize : ∀ i, (P i).card = 6)
    (hadj : ∀ i j, Disjoint (P i) (P j) ↔ ShortWalk.closedNextTo i j)
    (hpair : ∀ i j, i ≠ j →
      (P i ∩ P j).card = 0 ∨ (P i ∩ P j).card = 2 ∨ (P i ∩ P j).card = 3)
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (P i ∩ P j ∩ P k).card ≤ 2) :
    n = 5 := by
  obtain ⟨e,ord⟩ := ordered_rename P
  have h := path_transport P e true hinj hsize (fun i j hij => by
    rw [hadj]
    have hij' : i.val < j.val := hij
    simp [ShortWalk.closedNextTo, ShortWalk.nextTo, show j.val + 1 ≠ i.val by omega,
      show j.val ≠ 0 by omega]) hpair htriple
  have cases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases cases with hn' | hn' | hn' | hn' | hn'
  · obtain ⟨ha,_,hc⟩ := first_three h ord hn
    have contra := closing_edge h (j := 2) (by decide) (by omega)
    rw [ha,hc] at contra
    exact False.elim ((by decide : ¬ Disjoint A C) contra)
  · obtain ⟨ha,_,_,hd⟩ := first_four h ord (by omega)
    have contra := closing_edge h (j := 3) (by decide) (by omega)
    rw [ha,hd] at contra
    exact False.elim ((by decide : ¬ Disjoint A D) contra)
  · exact hn'
  · obtain ⟨ha,_,_,_,_,hf⟩ := first_six h ord (by omega)
    have contra := closing_edge h (j := 5) (by decide) (by omega)
    rw [ha,hf] at contra
    exact False.elim ((by decide : ¬ Disjoint A F) contra)
  · obtain ⟨ha,_,_,_,_,_,hg⟩ := first_seven h ord (by omega)
    have contra := closing_edge h (j := 6) (by decide) (by omega)
    rw [ha,hg] at contra
    exact False.elim ((by decide : ¬ Disjoint A G) contra)

/-- The explicit normalized seven-block prefix. -/
def blocks7 (i : Fin 7) : Block := [A,B,C,D,E,F,G].get ⟨i.val, by exact i.isLt⟩

/-- Every open induced seven-block disjointness path has the same normalized prefix. -/
theorem open_seven (P : Fin 7 → Block)
    (hinj : Function.Injective P) (hsize : ∀ i, (P i).card = 6)
    (hadj : ∀ i j, Disjoint (P i) (P j) ↔ ShortWalk.nextTo i j)
    (hpair : ∀ i j, i ≠ j →
      (P i ∩ P j).card = 0 ∨ (P i ∩ P j).card = 2 ∨ (P i ∩ P j).card = 3)
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (P i ∩ P j ∩ P k).card ≤ 2) :
    ∃ e : Equiv.Perm (Fin 15), ∀ i, (P i).map e.symm.toEmbedding = blocks7 i := by
  obtain ⟨e,ord⟩ := ordered_rename P
  have h := path_transport P e false hinj hsize (fun i j hij => by
    rw [hadj]
    have hij' : i.val < j.val := hij
    simp [ShortWalk.nextTo, show j.val + 1 ≠ i.val by omega]) hpair htriple
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := first_seven h ord (by decide)
  refine ⟨e, fun i => ?_⟩
  rw [← atNat_eq (P := fun j => (P j).map e.symm.toEmbedding) i.isLt]
  fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he | exact hf | exact hg

end Design16.NormalizedPath

#print axioms Design16.NormalizedPath.closed_length_five
#print axioms Design16.NormalizedPath.open_seven


