module

public import Lemma040.EPAggregate
public import Lemma040.EPTotals
public import Lemma040.EPNamed

@[expose] public section

namespace Capacity16.EPCase
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- The only geometric input concerns masks on the twelve core labels.
Weights remain the original positive integers on their given support. -/
theorem eight (g : Pencil8.Geometry) {k v : Nat} {A : Finset (Finset Nat)}
    {w : Finset Nat → Nat} (h : Weighted k v A w) (hk : 0 < k) (hv : 41*k ≤ 12*v)
    (sub : Heavy16.Certificate.pencils8 ⊆ Weighted.fours A) :
    5*v ≤ 15*k + 12*((4*k-v)/3) := by
  rw [Pencil8.literal] at sub
  have free := Pencil8.no_class g h hk hv sub
  have shape : ∀ F ∈ Weighted.fours A, Pencil8.Shape F :=
    fun _ f => (Pencil8.shape_four g h sub free f).2
  obtain ⟨O,E,p⟩ := Pencil8.make_plan h
  have count := p.count
  have fee := Pencil8.primary g p h hk hv sub free
  refine Pencil8.totals hv (by omega) fee ?_
  by_cases full : Pencil8.ninth ∈ A
  · exact Or.inr ⟨(Pencil8.nine_bound h sub full shape free).1,
      Pencil8.secondary g p h hk hv sub free shape full⟩
  · exact Or.inl (Pencil8.contact h sub full shape free)

end Capacity16.EPCase
