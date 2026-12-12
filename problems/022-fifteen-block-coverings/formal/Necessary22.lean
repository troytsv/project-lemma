import Margins22
open Finset
namespace Stars15.Grid
open Inverse

namespace Naming
variable {z : Model} {c : Chart z} (n : Naming c)

theorem recover {h : Frame z} (a : c.Axes h) (rank : ∀ p ∈ z.s, 4 ≤ p.card)
    (p : Edge) : p ∈ z.s ↔ (∃ u, p = (point u).image n.σ) ∨
        (∃ b, 0 < n.array b.1 b.2 ∧ p = (cell b).image n.σ) := by
  constructor
  · intro hp
    rcases (rank p hp).eq_or_lt with e|lt
    · have pf : p ∈ z.F := mem_filter.mpr ⟨hp,e.symm⟩
      obtain ⟨u,hu⟩ := (c.atXY h).surjective ⟨p,pf⟩
      exact Or.inl ⟨u,by rw [n.points a,hu]⟩
    · obtain ⟨b,rfl⟩ := n.cover h (show p ∈ z.G from mem_filter.mpr ⟨hp,lt⟩)
      exact Or.inr ⟨b,(n.positive h b).mpr hp,rfl⟩
  · rintro (⟨u,rfl⟩ | ⟨b,pos,rfl⟩)
    · rw [n.points a]
      exact (mem_filter.mp (c.atXY h u).property).1
    · exact (n.positive h b).mp pos

theorem onPoint {h : Frame z} (a : c.Axes h) (u : Point) :
    restricted z.s z.w ((point u).image n.σ) = 5 := by
  rw [n.points a,restricted,ite_eq_left (mem_filter.mp (c.atXY h u).property).1]
  exact h.five _ (c.atXY h u).property

end Naming

/-- Zero extension is done in the original coordinates. Values of the input
function outside the given family are arbitrary. A single permutation transports
both the surviving types and their weights, including all three extra labels. -/
theorem necessity (s : Family) (w : Edge → ℝ)
    (meet : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (nonneg : ∀ p ∈ s, 0 ≤ w p)
    (cap : ∀ x, (∑ p ∈ s with x ∈ p, w p) ≤ 24)
    (mass : (∑ p ∈ s, w p) = 81) :
    let S := s.filter (fun p => 0 < w p)
    let W := restricted s w
    ∃ (σ : Equiv.Perm Site) (M : Matrix43),
      (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = 9) ∧ (∀ j, ∑ i, M i j = 12) ∧
      (∀ e, e ∈ S ↔ (∃ u, e = (point u).image σ) ∨
        (∃ b, 0 < M b.1 b.2 ∧ e = (cell b).image σ)) ∧
      (∀ u, W ((point u).image σ) = 5) ∧ (∀ b, W ((cell b).image σ) = M b.1 b.2) ∧
      (∀ e ∉ S, W e = 0) := by
  let S := s.filter (fun p => 0 < w p)
  have sub : S ⊆ s := filter_subset _ _
  have gone (p : Edge) (hp : p ∈ s) (out : p ∉ S) : w p = 0 :=
    le_antisymm (not_lt.mp (fun v => out (mem_filter.mpr ⟨hp,v⟩))) (nonneg p hp)
  have same : (∑ p ∈ S, w p) = 81 := (sum_subset sub gone).trans mass
  have tight (x : Site) : (∑ p ∈ S with x ∈ p, w p) ≤ 24 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
      (fun p hp _ => nonneg p (mem_filter.mp hp).1)) (cap x)
  have hi (p : Edge) (hp : p ∈ S) (q : Edge) (hq : q ∈ S) :=
    meet p (sub hp) q (sub hq)
  have pos (p : Edge) (hp : p ∈ S) : 0 < w p := (mem_filter.mp hp).2
  let z : Model := ⟨S,w,hi,fun p hp => (pos p hp).le,same.ge,tight⟩
  have h := rigidity z pos
  have rank := (classify S w hi pos tight same.ge).2.2.1
  obtain ⟨c,a⟩ := Chart.orient h
  let n := naming c h
  have extW (e : Edge) : restricted s w e = restricted z.s z.w e := by
    change restricted s w e = restricted S w e
    by_cases he : e ∈ S
    · rw [restricted,restricted,ite_eq_left he,ite_eq_left (sub he)]
    · rw [restricted,restricted,ite_eq_right he]
      split
      · exact gone _ (by assumption) he
      · rfl
  refine ⟨n.σ,n.array,n.nonneg,n.rowSum h,n.colSum h,n.recover a rank,?_,?_,?_⟩
  · exact fun u => (extW _).trans (n.onPoint a u)
  · exact fun _ => extW _
  · intro e out
    rw [extW,restricted,ite_eq_right out]

#print axioms necessity
end Stars15.Grid
