module

public import Proof.BoxEnds

@[expose] public section

namespace ThinWrap.Peel

-- Keep the directed incidences by reading them in the old coordinates.
theorem Rope.transform {A B : V → Prop} {x y : V} (D : Rope A x y)
    (f g : V → V) (gf : ∀ p, g (f p) = p) (fg : ∀ p, f (g p) = p)
    (cov : ∀ p, A p ↔ B (f p)) (go : ∀ p q, diag p q → diag (f p) (f q)) :
    Rope B (f x) (f y) := by
  obtain ⟨E,e⟩ := D
  have mem (p : V) : A (g p) ↔ B p := by
    rw [cov (g p), fg p]
  have swap (p q : V) : g p = q ↔ p = f q :=
    ⟨fun eq => (fg p).symm.trans (congrArg f eq), fun eq => (congrArg g eq).trans (gf q)⟩
  refine ⟨fun p q => E (g p) (g q), (cov x).mp e.left, (cov y).mp e.right,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q edge
    obtain ⟨hp,hq,d⟩ := e.valid edge
    have step := go (g p) (g q) d
    rw [fg p, fg q] at step
    exact ⟨(mem p).mp hp, (mem q).mp hq, step⟩
  · intro p q edge
    exact e.anti edge
  · intro p edge
    change E (g p) (g (f x)) at edge
    rw [gf x] at edge
    exact e.first edge
  · intro p edge
    change E (g (f y)) (g p) at edge
    rw [gf y] at edge
    exact e.last edge
  · intro p hp ne
    obtain ⟨u,hu⟩ := e.next ((mem p).mpr hp) (fun eq => ne ((swap p y).mp eq))
    exact ⟨f u, fun q => (hu (g q)).trans (swap q u)⟩
  · intro p hp ne
    obtain ⟨u,hu⟩ := e.prev ((mem p).mpr hp) (fun eq => ne ((swap p x).mp eq))
    exact ⟨f u, fun q => (hu (g q)).trans (swap q u)⟩
  · intro P step p hp
    have link : ∀ i j, E i j → (P (f i) ↔ P (f j)) := by
      intro i j ij
      apply step
      change E (g (f i)) (g (f j))
      rw [gf i, gf j]
      exact ij
    have h := e.constant (fun i => P (f i)) link (g p) ((mem p).mpr hp)
    change P (f (g p)) ↔ P (f x) at h
    rw [fg p] at h
    exact h

-- Shorten the two sweeps by one site each. This replaces the two
-- southeast corner sites by a direct step between their neighbours.
theorem sTrim (h : Int) (hh : 3 ≤ h) :
    Rope (fun p => 0 ≤ p.1 ∧ p.1 ≤ 2*h ∧ 0 ≤ p.2 ∧ p.2 ≤ 2*h ∧
      (p.1+p.2)%2=1 ∧ p.1+p.2 < 4*h-1) (0,1) (2*h-1,0) := by
  have side : Rope (tall (2*h-1) 1 (2*h-2)) (1,2*h) (2*h-2,2*h-1) := by
    apply tallRun <;> simp only [tall] <;> omega
  have base : Rope (flat (2*h-1) 0 (2*h-2)) (2*h-1,0) (2*h-1,2*h-2) := by
    apply flatRun <;> simp only [flat] <;> omega
  have far := side.join base.reverse (by
    intro p hp hq
    simp only [flat,tall] at hp hq
    omega) ⟨Or.inl (by omega),Or.inr (by omega)⟩
  have top : Rope (flat 0 2 (2*h-1)) (1,2) (0,2*h-1) := by
    apply flatRun <;> simp only [flat] <;> omega
  have secondArc := top.join far (by
    intro p hp hq
    simp only [flat,tall] at hp hq
    omega) ⟨Or.inl (by omega),Or.inl (by omega)⟩
  have firstArc : Rope (tall 0 0 (2*h-2)) (0,1) (2*h-2,1) := by
    apply tallRun <;> simp only [tall] <;> omega
  have middle := (sAt 2 2 (h-2) (by omega) (by omega)).reverse
  have inside := firstArc.join middle (by
    intro p hp hq
    simp only [tall,sBox] at hp hq
    omega) ⟨Or.inr (by omega),Or.inl (by omega)⟩
  have allArcs := inside.join secondArc (by
    intro p hp hq
    simp only [flat,tall,sBox] at hp hq
    omega) ⟨Or.inr (by omega),Or.inr (by omega)⟩
  refine allArcs.same ?_ rfl rfl
  intro p
  simp only [flat,tall,sBox]
  omega

end ThinWrap.Peel
