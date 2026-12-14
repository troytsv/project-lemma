module

public import Design013.SixMarked
public import Design013.SixEven

@[expose] public section

open Finset Design16.FourthOrder.SixMarked
namespace Design16.FourthOrder

theorem no_six_equal_four_counts (F : Finset Points) (K : Points) (x y : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 6) (hx : x ∉ K) (hy : y ∉ K) (xy : x ≠ y)
    (high : ∀ B ∈ F, 4 < (K ∩ B).card → B = insert x K ∨ B = insert y K)
    (zeroCover : n F K 0 ∅ + n F K 0 {x,y} = n F K 0 {x} + n F K 0 {y})
    (noJoint : n F K 0 {x,y} = 0)
    (oneX : n F K 1 {x} = 0) (oneY : n F K 1 {y} = 0)
    (fourX : n F K 4 {x} = 0) (fourY : n F K 4 {y} = 0)
    (twoCover : n F K 2 ∅ + n F K 2 {x,y} = n F K 2 {x} + n F K 2 {y}) : False := by
  classical
  have cover (i : ℕ)
      (eq : n F K i ∅ + n F K i {x,y} = n F K i {x} + n F K i {y})
      (B : Points) (hb : B ∈ F) (hi : (K ∩ B).card = i) : x ∈ B ∨ y ∈ B := by
    have h := split_xy (bucket F K i) x y ∅
    simp only [insert_empty_eq] at h
    change hit _ _ + hit _ _ = hit _ _ + hit _ _ at eq
    have none : avoid (bucket F K i) x y = ∅ := card_eq_zero.mp (by
      simp only [empty_hit] at h eq; omega)
    by_contra! hn
    have mem : B ∈ avoid (bucket F K i) x y :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hi⟩,hn⟩
    exact notMem_empty B (none ▸ mem)
  have exclude (i : ℕ) (R : Points) (eq : n F K i R = 0)
      (B : Points) (hb : B ∈ F) (hi : (K ∩ B).card = i) : ¬R ⊆ B := by
    intro sub
    have mem : B ∈ (bucket F K i).filter (R ⊆ ·) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hi⟩,sub⟩
    exact notMem_empty B (card_eq_zero.mp eq ▸ mem)
  apply no_six_symmetric_four F K x y sz bal hk hx hy xy high
  · intro B hb h
    have cov := cover _ zeroCover B hb h
    have exc := exclude _ _ noJoint B hb h
    simp only [insert_subset_iff,singleton_subset_iff] at exc
    tauto
  · intro B hb h
    simpa only [singleton_subset_iff] using
      And.intro (exclude _ _ oneX B hb h) (exclude _ _ oneY B hb h)
  · intro B hb h
    simpa only [singleton_subset_iff] using
      And.intro (exclude _ _ fourX B hb h) (exclude _ _ fourY B hb h)
  · exact cover _ twoCover

end Design16.FourthOrder
