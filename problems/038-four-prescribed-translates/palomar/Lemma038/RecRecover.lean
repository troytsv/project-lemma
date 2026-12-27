module

public import Lemma038.RecMain

@[expose] public section

/-! A bounded, computable test on the shifts. On a square we use just the
original multiplicities. Off the plane we must return the empty set,
even if some individual rows have no singleton. -/
namespace AbelianFour.Stability.Recognition
open Finset AbelianTriple
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Try an origin and the ends of the two incident sides, all in T. -/
def squareTest (T : Finset G) : Bool :=
  decide (∃ t ∈ T, ∃ u ∈ T, ∃ v ∈ T, T = square t (u-t) (v-t) ∧
    u-t ≠ 0 ∧ v-t ≠ 0 ∧ u-t ≠ v-t ∧ u-t ≠ -(v-t) ∧
    (u-t)+(u-t)+(u-t) = 0 ∧ (v-t)+(v-t)+(v-t) = 0)

theorem test_correct (T : Finset G) :
    squareTest T = true ↔ ∃ t a b : G, T = square t a b ∧ Axes a b := by
  unfold squareTest
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨t,_,u,_,v,_,h,p⟩
    exact ⟨t,u-t,v-t,h,p⟩
  · rintro ⟨t,a,b,h,p⟩
    subst T
    refine ⟨t,by simp [square],t+a,by simp [square],t+b,by simp [square],?_⟩
    rw [add_sub_cancel_left,add_sub_cancel_left]
    exact ⟨rfl,p⟩

def recover (S T : Finset G) : Finset G :=
  if squareTest T then survivors S T else ∅

/-- A row-by-row description of the greatest equality subset. -/
theorem recovery (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card) :
    let R := recover S T
    R ⊆ S ∧ (sums R T).card = 2*R.card ∧
    (∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R) ∧
    ∀ x : G, x ∈ R ↔ x ∈ S ∧ (∃ t a b : G, T = square t a b ∧ Axes a b) ∧
      ∀ i ∈ T, x+i ∉ singles S T := by
  dsimp only [recover]
  split
  · rename_i plane
    obtain ⟨t,a,b,sq,ax⟩ := (test_correct T).mp plane
    obtain ⟨sub,mem,_,_,same,all,_⟩ := square_pass S T ap t a b sq ax
    refine ⟨sub,same,all,fun x => ?_⟩
    rw [mem x]
    exact ⟨fun h => ⟨h.1,⟨t,a,b,sq,ax⟩,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  · rename_i miss
    have off := mt (test_correct T).mpr miss
    have none := Joint.only_empty S T ap ft n off
    refine ⟨empty_subset _,(none ∅ (empty_subset S)).mpr rfl,?_,?_⟩
    · intro U sub e
      exact ((none U sub).mp e).le
    · intro x
      exact ⟨fun hx => False.elim (notMem_empty x hx),fun h => False.elim (off h.2.1)⟩

end AbelianFour.Stability.Recognition
