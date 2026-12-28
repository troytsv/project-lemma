module

public import Lemma040.Setup

@[expose] public section

namespace Heavy.Global
open Column Finset
set_option autoImplicit false

theorem same_code {x y : Nat} (hx : x < 2^16) (hy : y < 2^16)
    (eq : cells x = cells y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 16
  · have t : i ∈ cells x ↔ i ∈ cells y := by rw [eq]
    simp only [mem_cells, h, true_and] at t
    cases u : x.testBit i <;> cases v : y.testBit i <;> simp_all
  · have n : 2^16 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx n),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy n)]

theorem checkedRoot (F : List Nat) (h : shape F = true) :
    (F.map cells).Nodup ∧ (∀ x ∈ F, count x = 4) ∧ ∀ x ∈ F, x < 2^16 := by
  induction F with
  | nil => simp
  | cons x xs ih =>
    simp only [shape, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hx,sz⟩,haveTail⟩,q⟩ := h
    obtain ⟨nd,sizes,bounds⟩ := ih q
    rw [List.map_cons, List.nodup_cons]
    refine ⟨⟨?_,nd⟩,?_,?_⟩
    · intro eq
      obtain ⟨y,hy,e⟩ := List.mem_map.mp eq
      have xy := same_code (bounds y hy) hx e
      have neq := (haveTail y hy).1
      rw [xy] at neq
      simp at neq
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact sz
      · exact sizes y mem
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact hx
      · exact bounds y mem

theorem fresh_info {F : List Nat} {s : Frame} {x : Nat} (ok : fresh F s x = true) :
    x < 2^16 ∧ ∀ z ∈ s.need F, x ≠ z := by
  simp only [fresh, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨ok.1.1,?_⟩
  intro z hz eq
  have neq := (ok.2 z hz).1
  rw [eq] at neq
  simp at neq

theorem newcomer {F : List Nat} {s : Frame} {x : Nat}
    (root : Root F) (fit : Fits F s) (ok : fresh F s x = true) :
    cells x ∉ fam F ∧ cells x ∉ fam s.fours := by
  obtain ⟨hx,other⟩ := fresh_info ok
  constructor
  · intro mem
    obtain ⟨a,ha,e⟩ := in_fam.mp mem
    exact other a (List.mem_append.mpr (Or.inr ha)) (same_code hx (root.small a ha) e.symm)
  · intro mem
    obtain ⟨a,ha,e⟩ := in_fam.mp mem
    exact other a (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ha))))
      (same_code hx (fit.small a ha) e.symm)

theorem child_fits {F : List Nat} {s : Frame} {x : Nat}
    (root : Root F) (fit : Fits F s) (ok : fresh F s x = true) :
    Fits F (s.child x) := by
  obtain ⟨hx,_⟩ := fresh_info ok
  obtain ⟨nf,ng⟩ := newcomer root fit ok
  unfold Frame.child
  split
  next pos =>
    have size := eq_of_beq pos
    constructor
    · change ((x :: s.fours).map cells).Nodup
      rw [List.map_cons, List.nodup_cons]
      exact ⟨fun h => ng (List.mem_toFinset.mpr h), fit.distinct⟩
    · intro S hs
      obtain ⟨a,ha,rfl⟩ := in_fam.mp hs
      rcases List.mem_cons.mp ha with rfl|mem
      · exact nf
      · exact fit.apart _ (in_fam.mpr ⟨a,mem,rfl⟩)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|mem
      · exact size
      · exact fit.size a mem
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|mem
      · exact hx
      · exact fit.small a mem
  next =>
    exact ⟨fit.distinct,fit.apart,fit.size,fit.small⟩

theorem has_child {F : List Nat} {s : Frame} {P : Family} {x : Nat} :
    Has F (s.child x) P ↔ Has F s P ∧ cells x ∈ P := by
  have added (a : Nat) : a ∈ (s.child x).need F ↔ a = x ∨ a ∈ s.need F := by
    unfold Frame.child
    split
    · simp only [Frame.need,List.mem_append,List.mem_cons,or_assoc]
      exact or_left_comm
    · simp only [Frame.need,List.mem_append,List.mem_cons,or_assoc]
  constructor
  · intro h
    exact ⟨fun a ha => h a ((added a).mpr (.inr ha)),h x ((added x).mpr (.inl rfl))⟩
  · rintro ⟨old,new⟩ a ha
    rcases (added a).mp ha with rfl|mem
    · exact new
    · exact old a mem

theorem child_deny (s : Frame) (x : Nat) : (s.child x).deny = s.deny := by
  unfold Frame.child
  split <;> rfl

theorem fam_append (xs ys : List Nat) : fam (xs ++ ys) = fam xs ∪ fam ys := by
  ext S
  simp only [in_fam,mem_union,List.mem_append]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact h.imp (fun hx => ⟨x,hx,rfl⟩) (fun hx => ⟨x,hx,rfl⟩)
  · rintro (⟨x,h,rfl⟩ | ⟨x,h,rfl⟩)
    · exact ⟨x,Or.inl h,rfl⟩
    · exact ⟨x,Or.inr h,rfl⟩

theorem top_mem {F : List Nat} {s : Frame} {P : Family} (fit : Fits F s)
    (hp : Eligible F P) (pos : Has F s P) : fam (F ++ s.fours) ⊆ fours P := by
  rw [fam_append]
  refine union_subset hp.chosen ?_
  intro S h
  obtain ⟨x,hx,rfl⟩ := in_fam.mp h
  exact in_fours.mpr ⟨pos x (by simp [Frame.need,hx]), (count_card x).symm.trans (fit.size x hx)⟩

theorem excludes_taken {F : List Nat} {s : Frame} {P : Family} {S : Finset Nat}
    (fit : Fits F s) (hp : Eligible F P) (neg : Avoids s P) (mem : S ∈ P) (big : 5 ≤ S.card) :
    ∀ x ∈ s.taken F, S ≠ cells x := by
  intro x hx eq
  subst S
  rcases List.mem_append.mp hx with ha|ha
  · rcases List.mem_append.mp ha with hg|hf
    · rw [← count_card, fit.size x hg] at big
      omega
    · have := (in_fours.mp (hp.chosen (in_fam.mpr ⟨x,hf,rfl⟩))).2
      omega
  · exact neg x ha mem

end Heavy.Global
