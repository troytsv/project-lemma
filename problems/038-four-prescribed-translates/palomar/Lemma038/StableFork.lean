module

public import Lemma038.StableSlot

@[expose] public section

/-! Charging a row with two incoming arrows. We write the row as r+i
and keep all shifts in their actual group coordinates. -/
namespace AbelianFour.Stability
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] {S T : Finset G} {r i j k d : G}

def PaidOne (S T : Finset G) (x : G) : Prop :=
  ∃ y ∈ S, ∃ s ∈ T, Single S T y s ∧ ∃ p ∈ T, Pay S T y s p x

def Paid [DecidableEq G] (S T : Finset G) (x : G) : Prop :=
  PaidOne S T x ∨ ∃ z ∈ layer S T 3, TriplePay S T z x

namespace Fund

omit [AddCommGroup G] in
lemma front (h : Four T i j k d) : Four T j i k d :=
  ⟨h.hb,h.ha,h.hc,h.hd,h.ab.symm,h.bc,h.bd,h.ac,h.ad,h.cd,
    fun t ht => by have := h.cases t ht; tauto⟩

omit [AddCommGroup G] in
lemma last (h : Four T i j k d) : Four T i j d k :=
  h.rot.swap.rot.rot.rot

lemma reflect (ap : Free S) (ne : j ≠ i)
    (hi : r+i ∈ S) (hj : r+j ∈ S) : r+i+i-j ∉ S :=
  fun hv => Rows.forbidden ap hj hi (fun e => ne (add_left_cancel e)) hv (by abel)

/-- If the diagonal sum has a second occurrence it has only one possible
partner outside the three known rows. -/
lemma double (ap : Free S) (h : Four T i j k d)
    (hi : r+i ∈ S) (hj : r+j ∈ S) (hk : r+k ∈ S)
    (other : ¬ Single S T (r+i) i) : r+i+i-d ∈ S := by
  by_contra miss
  apply other
  intro p hp ne
  rw [← add_sub_assoc]
  rcases h.cases p hp with e|e|e|e <;> subst p
  · exact (ne rfl).elim
  · exact reflect ap h.ab.symm hi hj
  · exact reflect ap h.ac.symm hi hk
  · exact miss

lemma double_reflect (ap : Free S) (ft : Free T) (h : Four T i j k d)
    (hi : r+i ∈ S) (jj : r+j+j-d ∈ S) : r+i+i+d-j-j ∉ S := by
  intro bad
  have ne : r+j+j-d ≠ r+i := by
    intro e
    have diag : i+d = j+j := by
      apply add_left_cancel (a := r)
      calc
        r+(i+d) = r+i+d := by abel
        _ = (r+j+j-d)+d := congrArg (· + d) e.symm
        _ = r+(j+j) := by abel
    exact h.ab (ft _ h.ha _ h.hb _ h.hd diag).1
  exact Rows.forbidden ap jj hi ne bad (by abel)

lemma first (h : Four T i j k d) (hj : r+j ∈ S) (hk : r+k ∈ S)
    (hi : r+i ∈ S) (ii : r+i+i-d ∈ S) (hd : r+d ∉ S)
    (sing : Single S T (r+j) j) : PaidOne S T (r+i) := by
  refine ⟨r+j,hj,j,h.hb,sing,i,h.ha,k,d,front h,Or.inl ⟨by abel,?_⟩⟩
  constructor
  · rwa [show r+j+(i-j)=r+i by abel]
  · rwa [show r+j+(k-j)=r+k by abel]
  · rwa [show r+j+(i-j)+(i-j)-(d-j)=r+i+i-d by abel]
  · rwa [show r+j+(d-j)=r+d by abel]

lemma triple [DecidableEq G] (h : Four T i j k d) (hi : r+i ∈ S)
    (ii : r+i+i-d ∈ S) (hd : r+d ∉ S)
    (jj : r+i+i+d-j-j ∉ S) (kk : r+i+i+d-k-k ∉ S)
    (jd : r+i+d-j ∈ S) (kd : r+i+d-k ∈ S) : Paid S T (r+i) := by
  let z := r+i+d
  have no : z-i ∉ S := by rwa [show z-i=r+d by unfold z; abel]
  have yes : z-d ∈ S := by rwa [show z-d=r+i by unfold z; abel]
  have acts : columns S T z = {j,k,d} := by
    ext p
    rw [mem_columns]
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro ⟨hp,m⟩
      rcases h.cases p hp with e|e|e|e
      · exact (no (e ▸ m)).elim
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
    · rintro (rfl|rfl|rfl)
      · exact ⟨h.hb,jd⟩
      · exact ⟨h.hc,kd⟩
      · exact ⟨h.hd,yes⟩
  right
  refine ⟨z,mem_filter.mpr ⟨mem_sums.mpr ⟨_,hi,d,h.hd,rfl⟩,?_⟩,i,d,h.ha,h.hd,rfl,?_,?_⟩
  · exact card_eq_three.mpr ⟨j,k,d,h.bc,h.bd,h.cd,acts⟩
  · intro p hp
    rcases h.cases p hp with e|e|e|e <;> subst p
    · exact iff_of_true no rfl
    · exact iff_of_false (not_not.mpr jd) h.ab.symm
    · exact iff_of_false (not_not.mpr kd) h.ac.symm
    · exact iff_of_false (not_not.mpr yes) h.ad.symm
  · intro p hp active
    rw [show z+i=r+i+i+d by unfold z; abel]
    rcases h.cases p hp with e|e|e|e <;> subst p
    · exact (no active).elim
    · exact iff_of_false jj h.bd
    · exact iff_of_false kk h.cd
    · rw [add_sub_cancel_right]
      exact iff_of_true ii rfl

end Fund
end AbelianFour.Stability
