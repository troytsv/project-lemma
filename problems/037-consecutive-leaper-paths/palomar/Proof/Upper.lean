module

public import Proof.Mixed

@[expose] public section

namespace Thin

open Finset Zebra

section Cycles

variable {V : Type*} {adj : V → V → Prop} {m : ℕ} {f : Fin m → V}

private theorem closing_parity (p : IsPath adj f) (c : Closes adj f)
    (color : V → ℕ) (flip : ∀ x y, adj x y → color x + color y = 1) :
    m % 2 = 0 := by
  have hm := c.1
  let z : Fin m := ⟨0, by omega⟩
  have parity (i : ℕ) (hi : i < m) :
      if i % 2 = 0 then color (f ⟨i, hi⟩) = color (f z)
      else color (f ⟨i, hi⟩) + color (f z) = 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have prev : i < m := by omega
      have step := flip _ _ (p.2 ⟨i, prev⟩ ⟨i+1, hi⟩ rfl)
      specialize ih prev
      split_ifs at ih ⊢ <;> omega
  have finalColor := parity (m-1) (by omega)
  have back := flip _ _ (c.2 ⟨m-1, by omega⟩ z (by change m-1+1 = m; omega) rfl)
  split_ifs at finalColor <;> omega

/-- If removing any one cover vertex leaves both colors, a cycle loses
    two visits from the mixed-cover bound. Cut at a covered end of the
    closing edge, so the remaining path needs no cyclic reindexing. -/
theorem mixed_cycle [DecidableEq V] (p : IsPath adj f) (c : Closes adj f)
    (T : Finset V) (hit : ∀ x y, adj x y → x ∈ T ∨ y ∈ T)
    (color : V → ℕ) (flip : ∀ x y, adj x y → color x + color y = 1)
    (mixed : ∀ v ∈ T, ∃ x ∈ T.erase v, ∃ y ∈ T.erase v, color x ≠ color y) :
    m + 2 ≤ 2 * T.card := by
  have hm := c.1
  have even := closing_parity p c color flip
  have cut (k : Fin m) (hk : f k ∈ T) (a : ℕ) (ha : a ≤ 1)
      (away : ∀ i : Fin (m-1), i.val + a ≠ k.val) : m + 2 ≤ 2 * T.card := by
    let pos (i : Fin (m-1)) : Fin m := ⟨i.val + a, by omega⟩
    let edge (x y : V) := adj x y ∧ x ≠ f k ∧ y ≠ f k
    have fresh (i : Fin (m-1)) : f (pos i) ≠ f k :=
      fun e => away i (congrArg Fin.val (p.1 e))
    have seg : IsPath edge (fun i : Fin (m-1) => f (pos i)) := by
      constructor
      · intro i j h
        have e := congrArg Fin.val (p.1 h)
        dsimp [pos] at e
        apply Fin.ext
        omega
      · intro i j h
        exact ⟨p.2 (pos i) (pos j) (by dsimp [pos]; omega), fresh i, fresh j⟩
    have cover (x y : V) (h : edge x y) : x ∈ T.erase (f k) ∨ y ∈ T.erase (f k) :=
      (hit x y h.1).imp (fun hx => mem_erase.mpr ⟨h.2.1, hx⟩)
        (fun hy => mem_erase.mpr ⟨h.2.2, hy⟩)
    have bound := mixed_cover seg (T.erase (f k)) cover color
      (fun x y h => flip x y h.1) (mixed (f k) hk)
    rw [card_erase_of_mem hk] at bound
    omega
  let startIdx : Fin m := ⟨0, by omega⟩
  let endIdx : Fin m := ⟨m-1, by omega⟩
  rcases hit _ _ (c.2 endIdx startIdx (by dsimp [endIdx]; omega) rfl) with hl | hf
  · exact cut endIdx hl 0 (by omega) (by intro i; dsimp [endIdx]; omega)
  · exact cut startIdx hf 1 le_rfl (by intro i; dsimp [startIdx]; omega)

end Cycles

def place (r n : ℕ) (x : Cell (r+1) n) : Cell (3*r+1) n :=
  (⟨r + x.1.val, by omega⟩, x.2)

def band (r n : ℕ) : Finset (Cell (3*r+1) n) :=
  univ.image (place r n)

theorem band_card (r n : ℕ) : (band r n).card = (r+1)*n := by
  have inj : Function.Injective (place r n) := by
    intro x y h
    have e := congrArg (fun z : Cell (3*r+1) n => z.1.val) h
    have col := congrArg Prod.snd h
    dsimp [place] at e
    exact Prod.ext (Fin.ext (Nat.add_left_cancel e)) col
  unfold band
  rw [card_image_of_injective _ inj, card_univ]
  change Fintype.card (Fin (r+1) × Fin n) = (r+1)*n
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem mem_band {r n : ℕ} (x : Cell (3*r+1) n) :
    x ∈ band r n ↔ r ≤ x.1.val ∧ x.1.val ≤ 2*r := by
  unfold band
  constructor
  · intro h
    obtain ⟨z, _, rfl⟩ := mem_image.mp h
    dsimp [place]
    omega
  · intro h
    let z : Cell (r+1) n := (⟨x.1.val - r, by omega⟩, x.2)
    refine mem_image.mpr ⟨z, mem_univ z, Prod.ext ?_ rfl⟩
    apply Fin.ext
    dsimp [place, z]
    omega

theorem band_hit {r n : ℕ} (x y : Cell (3*r+1) n) (e : Leap r x y) :
    x ∈ band r n ∨ y ∈ band r n := by
  rw [mem_band, mem_band]
  rcases e with ⟨h, _⟩ | ⟨h, _⟩ <;> unfold Gap at h <;> omega

def shade {h n : ℕ} (x : Cell h n) := (x.1.val + x.2.val) % 2

theorem shade_flip {r h n : ℕ} (x y : Cell h n) (e : Leap r x y) :
    shade x + shade y = 1 := by
  unfold shade
  rcases e with ⟨u, v⟩ | ⟨u, v⟩ <;> unfold Gap at u v <;> omega

/-- The four rows beginning at r contain two disjoint consecutive pairs.
    Even after losing a whole row, one pair survives in column zero. -/
theorem band_mixed {r n : ℕ} (hr : 3 ≤ r) (hn : 0 < n)
    (T : Finset (Cell (3*r+1) n)) (row : ℕ)
    (keep : ∀ x ∈ band r n, x.1.val ≠ row → x ∈ T) :
    ∃ x ∈ T, ∃ y ∈ T, shade x ≠ shade y := by
  obtain ⟨a, lo, hi, ne₀, ne₁⟩ :
      ∃ a : ℕ, r ≤ a ∧ a+1 ≤ 2*r ∧ a ≠ row ∧ a+1 ≠ row := by
    by_cases e : row ≤ r+1
    · exact ⟨r+2, by omega⟩
    · exact ⟨r, by omega⟩
  let x : Cell (3*r+1) n := (⟨a, by omega⟩, ⟨0, hn⟩)
  let y : Cell (3*r+1) n := (⟨a+1, by omega⟩, ⟨0, hn⟩)
  have hx := keep x ((mem_band x).mpr (by dsimp [x]; omega)) ne₀
  have hy := keep y ((mem_band y).mpr (by dsimp [y]; omega)) ne₁
  exact ⟨x, hx, y, hy, by dsimp [shade, x, y]; omega⟩

theorem open_bound {r n m : ℕ} (hr : 3 ≤ r) (hn : 0 < n)
    (p : OpenAt r (3*r+1) n m) : m ≤ 2*(r+1)*n := by
  obtain ⟨f, path⟩ := p
  rw [Nat.mul_assoc, ← band_card r n]
  exact mixed_cover path (band r n) band_hit shade shade_flip
    (band_mixed hr hn (band r n) 0 (fun _ h _ => h))

theorem closed_bound {r n m : ℕ} (hr : 3 ≤ r) (hn : 0 < n)
    (p : ClosedAt r (3*r+1) n m) : m+2 ≤ 2*(r+1)*n := by
  obtain ⟨f, path, close⟩ := p
  rw [Nat.mul_assoc, ← band_card r n]
  apply mixed_cycle path close (band r n) band_hit shade shade_flip
  intro v _
  apply band_mixed hr hn _ v.1.val
  intro x hx ne
  exact mem_erase.mpr ⟨fun eq => ne (congrArg (fun z : Cell (3*r+1) n => z.1.val) eq), hx⟩

end Thin
