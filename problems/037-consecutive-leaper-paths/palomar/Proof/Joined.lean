module

public import Proof.Banks

@[expose] public section

namespace Thin.Fold
variable {r m a : Int} {D : Design r m a} {s : State} {P : Dot → Prop}

/-- An invariant of a component and of all available switches is forced everywhere. -/
theorem Stable.covers (H : Stable D s P) (root : D.core P 1) (p : Dot) (h : Gnd r m a p) :
    P p := by
  have := D.sizes
  have left : ∀ i, 0≤i → i≤r → P (i,0) := by
    intro i l t
    by_cases lo : i=0
    · exact lo.symm ▸ H.start root (by omega) (by omega)
    by_cases hi : i=r
    · subst i
      exact H.finish root (by omega) (by omega)
    rcases D.L.twoLayers i (by omega) (by omega) with g|g
    · simpa using (H.onL root g (by omega) (by omega)).2
    exact (H.onL root g l (by omega)).1
  have right : ∀ i, 0≤i → i≤r → P (i,m-1) := by
    intro i l t
    by_cases lo : i=0
    · subst i
      exact H.start root (by omega) (by omega)
    by_cases hi : i=r
    · subst i
      exact H.finish root (by omega) (by omega)
    rcases D.R.twoLayers i (by omega) (by omega) with g|g
    · simpa using (H.onR root g (by omega) (by omega)).2
    exact (H.onR root g l (by omega)).1
  by_cases z : m≤p.2
  · exact D.fill H.pins.last.last left right p h z
  rcases p with ⟨k,i⟩
  simp only [Gnd] at h
  change ¬ m≤i at z
  by_cases u : k=0
  · subst k
    exact H.start root h.2.2.1 (by omega)
  by_cases v : k=r
  · subst k
    exact H.finish root h.2.2.1 (by omega)
  by_cases x : i=0
  · subst i
    exact left k h.1 h.2.1
  by_cases y : i=m-1
  · subst i
    exact right k h.1 h.2.1
  exact H.middle root (by omega) (by omega) (by omega) (by omega)

theorem Design.connected (D : Design r m a) : Joined (Gnd r m a) D.network := by
  intro s P fixed sw x y hx hy
  have H : Stable D s P := ⟨fixed,sw⟩
  by_cases w : D.core P 1
  · exact iff_of_true (H.covers w x hx) (H.covers w y hy)
  have G : Stable D s (fun z => ¬P z) :=
    ⟨fun _ _ _ l h => not_congr (fixed l h),fun t u v k => not_congr (sw t u v k)⟩
  exact iff_of_false (G.covers w x hx) (G.covers w y hy)

end Thin.Fold
