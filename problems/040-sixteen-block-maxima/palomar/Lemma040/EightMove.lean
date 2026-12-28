module

public import Lemma040.EightWorld

@[expose] public section

namespace Eight
open Column Cov.Rename
set_option autoImplicit false

private theorem slot_fits (p i : Nat) : slot p i < 16 :=
  Nat.and_lt_two_pow (p >>> (4*i)) (n := 4) (by decide : 15 < 2^4)

theorem image_bounded (p x : Nat) : image p x < 2^16 := by
  have aux (L : List Nat) : imageOn p x L < 2^16 := by
    induction L with
    | nil => exact (by decide : 0 < 2^16)
    | cons i rest ih =>
      change mark p x i ||| imageOn p x rest < 2^16
      refine Nat.or_lt_two_pow ?_ ih
      unfold mark
      split
      · exact Nat.pow_lt_pow_right (by decide : 1 < 2) (slot_fits p i)
      · decide
  exact aux (List.range 16)

theorem image_count {p : Nat} (hp : image p (2^16 - 1) = 2^16 - 1) (x : Nat) :
    count (image p x) = count x := by
  have inj := Cov.Rename.unique (onto hp)
  rw [count_card, count_card]
  symm
  refine Finset.card_bij (fun i _ => slot p i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨bound,bit⟩ := mem_cells.mp hi
    exact mem_cells.mpr ⟨slot_fits p i, (image_bits inj x i bound).symm.trans bit⟩
  · intro i hi j hj e
    exact inj i j (mem_cells.mp hi).1 (mem_cells.mp hj).1 e
  · intro j hj
    obtain ⟨i,hi,bit,e⟩ := (image_hit _ _ _).mp (mem_cells.mp hj).2
    exact ⟨i, mem_cells.mpr ⟨hi,bit⟩, e⟩

/-- Rename the whole board, preserving point IDs and multiplicities. The target
    may forget paid masks. Its retained masks need only have actual witnesses. -/
theorem move {s t : Pos} {x p : Nat} {a : Family} (old : Occurs s a)
    (choice : Choice s a x) (toT : Target s x p t)
    (pos : ∀ z ∈ t.paid, 4 ≤ Column.count z) : ∃ b : Family, Occurs t b := by
  obtain ⟨hp,sub,tag,keep⟩ := toT
  have sur := onto hp
  have inj := Cov.Rename.unique sur
  let rows : Point → Nat := fun i => image p (a.row i)
  have size (i : Point) : count (rows i) = count (a.row i) := image_count hp _
  have bit (j : Nat) (hj : j < 16) (i : Point) :
      (rows i).testBit (slot p j) = (a.row i).testBit j :=
    (image_bits inj _ j hj).symm
  have hit (i k : Point) : intersects (rows i) (rows k) := by
    obtain ⟨j,hj,hi,hk⟩ := a.hit i k
    exact ⟨slot p j, slot_fits p j, (bit j hj i).trans hi, (bit j hj k).trans hk⟩
  have load (j : Nat) (hj : j < 16) : pop rows j = 8 := by
    obtain ⟨i,hi,rfl⟩ := sur j hj
    rw [← a.load i hi]
    unfold pop
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro k _
    rw [bit i hi k]
  have low (j : Nat) (hj : j < 16) : popLow rows (slot p j) = popLow a.row j := by
    unfold popLow
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    rw [size i, bit j hj i]
  have total : nLow rows = nLow a.row := by
    unfold nLow
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    rw [size i]
  have transfer (d : Nat) (le : ∀ j < 16, popLow a.row j ≤ d) :
      ∀ j < 16, popLow rows j ≤ d := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := sur j hj
    rw [low i hi]
    exact le i hi
  let b : Family := ⟨rows, fun i => image_bounded p (a.row i),
    fun i => (a.large i).trans_eq (size i).symm, hit, load⟩
  refine ⟨b, ⟨?_, ?_, ?_⟩⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (sub z hz)
    obtain ⟨i,hi⟩ : ∃ i, a.row i = y := by
      rcases List.mem_cons.mp hy with rfl | mem
      · rcases choice.present with zero | witness
        · have h := pos _ hz
          rw [image_count hp, zero] at h
          exact False.elim ((by decide : ¬ 4 ≤ count 0) h)
        · exact witness
      · exact old.present _ mem
    exact ⟨i, congrArg (image p) hi⟩
  · change Marked t rows
    have src := old.maximum
    by_cases hs : s.tag = 9
    · rw [Marked, ite_eq_left hs] at src
      rw [ite_eq_left hs] at tag
      by_cases hx : x = 0
      · rw [ite_eq_left hx] at tag
        rw [Marked, ite_eq_right tag.1, tag.2, ← choice.close hs hx]
        exact ⟨transfer _ src, slot p 0, slot_fits p 0, low 0 (by decide)⟩
      · rw [ite_eq_right hx] at tag
        have h0 := low 0 (by decide)
        rw [tag.2] at h0
        rw [Marked, ite_eq_left tag.1, h0]
        exact transfer _ src
    · rw [Marked, ite_eq_right hs] at src
      rw [ite_eq_right hs] at tag
      rw [Marked, ite_eq_right tag.1, tag.2]
      obtain ⟨i,hi,e⟩ := src.2
      exact ⟨transfer _ src.1, slot p i, slot_fits p i, (low i hi).trans e⟩
  · intro high
    obtain ⟨hx,e⟩ := keep high
    exact total.trans ((choice.finalLows hx).trans e.symm)

end Eight
