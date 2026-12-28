module

public import Lemma040.S16Lift
public import Lemma040.S16Patterns

@[expose] public section

namespace Sparse16
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {α ι : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every feasible point can reach a rigid one, with no loss of value. -/
theorem finish [DecidableEq α] (X : Finset α) (I : Finset ι) (a : ι → α → K)
    (k : K) (c u : α → K)
    (ha : ∀ i ∈ I, ∀ x ∈ X, 0 ≤ a i x)
    (hit : ∀ x ∈ X, ∃ i ∈ I, 0 < a i x)
    (hu : System X I a k u) :
    ∃ v : α → K, System X I a k v ∧ Rigid X I a v ∧
      (∀ x ∈ X, u x = 0 → v x = 0) ∧ (∑ x ∈ X, c x * u x) ≤ (∑ x ∈ X, c x * v x) := by
  obtain ⟨v,hv,hz,rows,gain,rigid⟩ := compress X I a c u ha hit hu.1
  exact ⟨v,⟨hv,fun i hi => (rows i hi).trans (hu.2 i hi)⟩,rigid,hz,gain⟩

omit [IsStrictOrderedRing K] in
theorem same_on_support {X : Finset α} {I : Finset ι} {a : ι → α → K}
    {u v : α → K} {k : K} (hu : System X I a k u) (hv : System X I a k v)
    (regular : Rigid X I a u) (zeros : ∀ x ∈ X, u x = 0 → v x = 0) :
    ∀ x ∈ X, u x = v x := by
  let d := fun x => u x - v x
  have hz (x) (hx : x ∈ X) (e : u x = 0) : d x = 0 := by
    unfold d
    rw [e,zeros x hx e,sub_zero]
  have ker (i) (hi : i ∈ I) : (∑ x ∈ X, a i x * d x) = 0 := by
    simp only [d,mul_sub,sum_sub_distrib,hu.2 i hi,hv.2 i hi,sub_self]
  intro x hx
  exact sub_eq_zero.mp (regular d hz ker x hx)

/-- A maximum is attained. First discard nonrigid candidates, then use
uniqueness of the value for each pattern of zero coordinates. -/
theorem top [DecidableEq α] (X : Finset α) (I : Finset ι) (a : ι → α → K)
    (k : K) (c : α → K)
    (ha : ∀ i ∈ I, ∀ x ∈ X, 0 ≤ a i x)
    (hit : ∀ x ∈ X, ∃ i ∈ I, 0 < a i x)
    (live : ∃ u, System X I a k u) :
    ∃ v : α → K, System X I a k v ∧ Rigid X I a v ∧
      ∀ w : α → K, System X I a k w → (∑ x ∈ X, c x * w x) ≤ (∑ x ∈ X, c x * v x) := by
  let ok (u : α → K) := System X I a k u ∧ Rigid X I a u
  let obj (u : α → K) := ∑ x ∈ X, c x * u x
  have witness : ∃ u, ok u := by
    obtain ⟨u,hu⟩ := live
    obtain ⟨v,hv,h,_⟩ := finish X I a k c u ha hit hu
    exact ⟨v,hv,h⟩
  have one (u) (hu : ok u) (v) (hv : ok v)
      (same : ∀ x ∈ X, u x = 0 ↔ v x = 0) : obj u = obj v := by
    have eq := same_on_support hu.1 hv.1 hu.2 fun x hx => (same x hx).mp
    exact sum_congr rfl fun x hx => congrArg (c x * ·) (eq x hx)
  obtain ⟨v,hv,le⟩ := by_pattern X (fun u x => u x = 0) obj ok witness one
  refine ⟨v,hv.1,hv.2,?_⟩
  intro u hu
  obtain ⟨z,hz,h,_,gain⟩ := finish X I a k c u ha hit hu
  exact gain.trans (le z ⟨hz,h⟩)

end Sparse16
