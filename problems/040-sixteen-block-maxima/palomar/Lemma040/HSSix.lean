module

public import Lemma040.HSMass
public import Lemma040.HSChoice

@[expose] public section

namespace Heavy16
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {A F : Family} {w v : Weight} {x : ℝ}

theorem exists_top (h : Bounds A v) : ∃ F x, Top A v F x := by
  obtain ⟨F,x,a,b,c,d,e⟩ := choose_six (fours A v) v h.low
  exact ⟨F,x,a,b,c,d,e⟩

theorem tail_bound (p : Top A v F x) :
    U A v ≤ (∑ S ∈ F, v S) + ((t A v-6 : Nat):ℝ)*x := by
  have r : (∑ S ∈ fours A v \ F, v S) ≤ ∑ _S ∈ fours A v \ F, x := by
    refine sum_le_sum ?_
    intro S hs
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hs
    exact p.outside S hi ho
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset p.selected,p.six] at r
  unfold U t
  rw [← sum_sdiff p.selected, add_comm]
  exact add_le_add le_rfl r

/-- Every possible choice at the cutoff works for the very same weighting. -/
theorem any_top (h : Scaled A w v) (p : Top A v F x) : Selected A v F x := by
  have b := bounds h
  have sub : F ⊆ A := fun _ hs => (mem_four (p.selected hs)).1
  have four : ∀ S ∈ F, S.card = 4 := fun _ hs => (mem_four (p.selected hs)).2.2
  obtain ⟨T,ht,eq⟩ := p.attained
  have pos : 0 < x := eq ▸ (mem_four (p.selected ht)).2.1
  have cap : x ≤ 7 := eq ▸ b.weight T (sub ht) (four T ht)
  have full : max 39 ((57*(t A v:ℝ)-381)/5) ≤ (∑ S ∈ F, v S) + ((t A v-6:Nat):ℝ)*x := by
    apply le_trans _ (tail_bound p)
    exact max_le (by linarith only [b.incidence,b.cost]) (by linarith only [b.high])
  refine ⟨?_,tail_bound p,p.six,fun S hs => h.sub S (sub hs),
    fun S hs T ht => h.meet S (sub hs) T (sub ht),four,pos,p.attained,
    fun S hs => ⟨p.inside S hs,b.weight S (sub hs) (four S hs)⟩,?_,?_,
    ⟨b.low,b.top⟩,full,uniform_bound _ _ _ b.low pos cap full⟩
  · intro S ha sz outside
    by_cases hp : 0 < v S
    · exact p.outside S (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hp⟩,sz⟩) outside
    · exact (le_of_not_gt hp).trans pos.le
  · intro S hs
    rw [contact,inter_self,four S hs,Nat.cast_ofNat]
    linarith
  · intro S hs
    have r := row h (sub hs) sub
    rw [four S hs,Nat.cast_ofNat] at r
    linarith only [r]

end Heavy16
