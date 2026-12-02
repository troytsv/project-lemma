import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace Design16.ShortWalk

open SimpleGraph

def nextTo {n : ℕ} (i j : Fin n) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

def closedNextTo {n : ℕ} (i j : Fin n) : Prop :=
  nextTo i j ∨ (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)

private theorem cycleAdj {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ closedNextTo i j := by
  have one (a b : Fin n) : (b-a).val = 1 ↔
      a.val + 1 = b.val ∨ (b.val = 0 ∧ a.val + 1 = n) := by
    rcases lt_or_ge b.val a.val with hab | hab
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hab)]
      omega
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hab)]
      omega
  rw [cycleGraph_adj', one, one]
  unfold closedNextTo nextTo
  tauto

private theorem cycleDegree {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((cycleGraph n).neighborSet i).ncard = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n-3, by omega⟩
  rw [ncard_neighborSet, cycleGraph_degree_three_le]

variable {V : Type*} [Finite V] {G : SimpleGraph V}

private theorem cycleInduced {n : ℕ} (hn : 3 ≤ n) (hG : G.IsCycles)
    {f : Fin n → V} (hInj : Function.Injective f)
    (hMap : ∀ i j, (cycleGraph n).Adj i j → G.Adj (f i) (f j)) :
    ∀ i j, G.Adj (f i) (f j) ↔ (cycleGraph n).Adj i j := by
  intro i j
  refine ⟨?_, hMap i j⟩
  have sub : f '' (cycleGraph n).neighborSet i ⊆ G.neighborSet (f i) := by
    rintro _ ⟨k, hk, rfl⟩
    exact hMap i k hk
  have imageSize : (f '' (cycleGraph n).neighborSet i).ncard = 2 := by
    rw [Set.ncard_image_of_injective _ hInj, cycleDegree hn]
  have nonempty : (G.neighborSet (f i)).Nonempty :=
    (Set.nonempty_of_ncard_ne_zero (by rw [imageSize]; decide)).mono sub
  have eq : f '' (cycleGraph n).neighborSet i = G.neighborSet (f i) :=
    Set.eq_of_subset_of_ncard_le sub (by rw [hG nonempty, imageSize])
  intro h
  obtain ⟨k, hk, he⟩ := eq.symm.subset (show f j ∈ G.neighborSet (f i) from h)
  exact hInj he ▸ hk

omit [Finite V] in
private theorem walkOrder {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    ∃ f : Fin p.length → V, Function.Injective f ∧ Set.range f = p.toSubgraph.verts ∧
      (∀ i j, (cycleGraph p.length).Adj i j → G.Adj (f i) (f j)) := by
  let f : Fin p.length → V := fun i => p.getVert i.val
  have hlen := hp.three_le_length
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j h
    exact Fin.ext (hp.getVert_injOn' (by simp; omega) (by simp; omega) h)
  · ext x
    rw [Walk.mem_verts_toSubgraph, Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, rfl, i.isLt.le⟩
    · rintro ⟨i, hx, hi⟩
      by_cases hlt : i < p.length
      · exact ⟨⟨i,hlt⟩, hx⟩
      · have he : i = p.length := by omega
        refine ⟨⟨0, by omega⟩, ?_⟩
        simpa [f,he] using hx
  · intro i j h
    rw [cycleAdj hlen] at h
    rcases h with (h | h) | ⟨h0,hend⟩ | ⟨h0,hend⟩
    · simpa [f, ← h] using p.adj_getVert_succ i.isLt
    · simpa [f, ← h] using (p.adj_getVert_succ j.isLt).symm
    · have hj : j.val = p.length - 1 := by omega
      simpa [f,h0,hj] using (p.adj_penultimate hp.not_nil).symm
    · have hi : i.val = p.length - 1 := by omega
      simpa [f,h0,hi] using p.adj_penultimate hp.not_nil

theorem component_ordering (hG : ∀ v, (G.neighborSet v).ncard = 2)
    {c : G.ConnectedComponent} {v : V} (hv : v ∈ c.supp) :
    ∃ (n : ℕ) (f : Fin n → V),
      3 ≤ n ∧ Function.Injective f ∧ Set.range f = c.supp ∧ c.supp.ncard = n ∧
        (∀ i j, G.Adj (f i) (f j) ↔ closedNextTo i j) := by
  have cycles : G.IsCycles := fun _ _ => hG _
  have nv : (G.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hG v]; decide)
  obtain ⟨w, hw, cover⟩ :=
    cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv nv
  obtain ⟨f, hinj, hr, he⟩ := walkOrder hw
  refine ⟨w.length, f, hw.three_le_length, hinj, hr.trans cover, ?_, ?_⟩
  · rw [← cover, ← hr, Set.ncard_range_of_injective hinj]
    simp
  · intro i j
    exact (cycleInduced hw.three_le_length cycles hinj he i j).trans (cycleAdj hw.three_le_length i j)

theorem short_obstruction (hG : ∀ v, (G.neighborSet v).ncard = 2)
    {c : G.ConnectedComponent} {v : V} (hv : v ∈ c.supp) (hfive : c.supp.ncard ≠ 5) :
    (∃ (n : ℕ) (f : Fin n → V),
        (n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 7) ∧ Function.Injective f ∧
        Set.range f = c.supp ∧ (∀ i j, G.Adj (f i) (f j) ↔ closedNextTo i j)) ∨
    (∃ f : Fin 7 → V, Function.Injective f ∧ Set.range f ⊆ c.supp ∧
        (∀ i j, G.Adj (f i) (f j) ↔ nextTo i j)) := by
  obtain ⟨n,f,hn,hinj,hr,hcard,hadj⟩ := component_ordering hG hv
  by_cases hs : n < 8
  · exact Or.inl ⟨n,f,by omega,hinj,hr,hadj⟩
  · right
    let g : Fin 7 → Fin n := fun i => ⟨i.val, by omega⟩
    refine ⟨f ∘ g, ?_, ?_, ?_⟩
    · apply hinj.comp
      intro i j h
      exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
    · rintro _ ⟨i,rfl⟩
      exact hr ▸ ⟨g i,rfl⟩
    · intro i j
      change G.Adj (f (g i)) (f (g j)) ↔ nextTo i j
      rw [hadj]
      unfold closedNextTo nextTo
      dsimp [g]
      omega

end Design16.ShortWalk


