module

public import Mathlib.Algebra.BigOperators.Field
public import Lemma031.Compatible78
public import Lemma031.Conclude78
public import Lemma031.FourStar

@[expose] public section

open Finset
namespace Stars15.Small

open Envelope Envelope.Boundary

/-- Recover eight positive rows with all degrees at most three in the
    original family. No upper bound on the weight or support size is assumed. -/
theorem eight {s : Family} {w : Edge → ℝ}
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (pos : ∀ p ∈ s, 0 < w p) (hc : ∀ i, load s w i ≤ 78)
    (hm : 261 ≤ ∑ p ∈ s, w p) : Eight s := by
  by_contra no
  have ban := valid hi (fun p hp => (pos p hp).le) hc hm no
  obtain ⟨t,v,sub,size,pv,more,cap,tight⟩ := simplify78 s w hi pos hm hc
  have r : Reduced t v := ⟨fun p hp q hq => hi p (sub hp) q (sub hq),
    pv,cap,size,tight,hm.trans more,fun F f => ban F (f.trans sub)⟩
  exact Frame78.contradiction ⟨t,v,r.hit,r.pos,r.low,r.cap,r.size,r.tight,r.nine,r.valid⟩

/-- Every four-set meeting the positive support lies in one completion.
    The ninth row need not have positive weight. -/
theorem shape (s : Family) (w : Edge → ℝ) (k : ℝ)
    (cp : 0 < k) (nn : ∀ p ∈ s, 0 ≤ w p)
    (hi : ∀ p ∈ s, 0 < w p → ∀ q ∈ s, 0 < w q → (p ∩ q).Nonempty)
    (hc : ∀ i, load s w i ≤ k) (hm : 87*k ≤ 26 * ∑ p ∈ s, w p) :
    ∃ F G : Family, F ⊆ s ∧ (∀ p ∈ F, 0 < w p) ∧ F.card = 8 ∧
      G = insert (univ.filter fun i => deg F i = 2) F ∧
      G.card = 9 ∧ (∀ p ∈ G, p.card = 4) ∧
      (∀ p ∈ G, ∀ q ∈ G, p ≠ q → (p ∩ q).card = 1) ∧
      (active G).card = 12 ∧ (∀ i ∈ active G, deg G i = 3) ∧
      ∀ p : Edge, p.card = 4 → (∀ q ∈ s, 0 < w q → (p ∩ q).Nonempty) → p ∈ G := by
  let A := s.filter fun p => 0 < w p
  let b (p : Edge) := 78 * w p / k
  have sub : A ⊆ s := filter_subset _ _
  have pos (p : Edge) (hp : p ∈ A) : 0 < w p := (mem_filter.mp hp).2
  have scaled (U : Family) : (∑ p ∈ U, b p) = 78 * (∑ p ∈ U, w p) / k := by
    simp only [b,←sum_div,←mul_sum]
  have mass : 261 ≤ ∑ p ∈ A, b p := by
    have same : ∑ p ∈ A, w p = ∑ p ∈ s, w p :=
      sum_subset sub fun p hp out => le_antisymm
        (le_of_not_gt (fun t => out (mem_filter.mpr ⟨hp,t⟩))) (nn p hp)
    rw [scaled,same,le_div_iff₀ cp]
    linarith
  have meet : ∀ p ∈ A, ∀ q ∈ A, (p ∩ q).Nonempty :=
    fun p hp q hq => hi p (sub hp) (pos p hp) q (sub hq) (pos q hq)
  have bp (p : Edge) (hp : p ∈ A) : 0 < b p :=
    div_pos (mul_pos (by norm_num) (pos p hp)) cp
  have loadA (i : Site) : load A b i ≤ 78 := by
    rw [load,scaled,div_le_iff₀ cp]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (show star A i ⊆ star s i from filter_subset_filter _ sub)
        (fun p hp _ => nn p (mem_filter.mp hp).1)).trans (hc i)) (by norm_num)
  obtain ⟨F,f,c,r,l,d⟩ := eight meet bp loadA mass
  have h : Selection A F b 78 := ⟨meet,fun p hp => (bp p hp).le,loadA,by linarith,f,c,r,l,d⟩
  obtain ⟨rows,cap,a,n⟩ := h.frame
  refine ⟨F,Selection.close F,f.trans sub,fun p hp => pos p (f hp),c,rfl,rows.nine,rows.four,
    rows.linear,by rw [a,n],fun _ hi' => rows.three cap hi',?_⟩
  intro p pc hits
  exact h.compatible pc fun q hq => hits q (sub hq) (pos q hq)

end Stars15.Small
