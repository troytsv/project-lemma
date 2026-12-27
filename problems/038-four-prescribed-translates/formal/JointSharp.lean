import JointStability
import StableFibreFault

/-! Sharpness is witnessed in the strict hypothesis, in one fixed group
with one fixed set of shifts. The endpoint test below also explains why
an empty remainder is allowed in the general deletion statement. -/
namespace AbelianFour.Stability.Joint
open AbelianTriple Finset

abbrev fixed : Finset Level.Board :=
  {((0,0),0),((0,1),0),((1,0),0),((1,1),0)}

/-- Include the empty equality remainder at r=0. -/
theorem exact_cost (r : ℕ) :
    let T := fixed
    Free T ∧ T.card = 4 ∧
    ∃ S R : Finset Level.Board, Free S ∧ S.card = 4*(r+1) ∧
      (sums S T).card = 2*S.card+1 ∧ R ⊆ S ∧ R.card = 4*r ∧
      (sums R T).card = 2*R.card ∧
      ∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R ∧ 4 ≤ S.card-U.card := by
  have h : fixed = Level.layer 0 Literal.rows := by decide +kernel
  intro T
  dsimp only [T]
  rw [h]
  exact (Level.sharp_family r).2.2

/-- No lower deletion coefficient is possible even after imposing
the small-gap test and any fixed lower bound on the number of rows. -/
theorem sharp (N : ℕ) :
    let T := fixed
    Free T ∧ T.card = 4 ∧
    ∃ S R : Finset Level.Board, Free S ∧ N < S.card ∧
      (sums S T).card = 2*S.card+1 ∧ 24*((sums S T).card-2*S.card) < S.card ∧
      R ⊆ S ∧ R.Nonempty ∧ S.card-R.card = 4 ∧
      (sums R T).card = 2*R.card ∧
      ∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R ∧ 4 ≤ S.card-U.card := by
  obtain ⟨ft,n,S,R,ap,sz,b,h,cr,eq,g⟩ := exact_cost (N+6)
  have small : 24*((sums S fixed).card-2*S.card) < S.card := by omega
  exact ⟨ft,n,S,R,ap,by omega,b,small,h,card_pos.mp (by omega),by omega,eq,g⟩

/-- Equality of the threshold cannot in general force a nonempty
remainder. Even with valid shifts the empty input passes the weak test. -/
theorem empty_boundary :
    let S : Finset Level.Board := ∅
    let T := fixed
    Free S ∧ Free T ∧ T.card = 4 ∧ 24*((sums S T).card-2*S.card) = S.card ∧
    ¬ ∃ R : Finset Level.Board, R ⊆ S ∧ R.Nonempty := by
  obtain ⟨ft,n,_⟩ := exact_cost 0
  intro S T
  refine ⟨?_,ft,n,?_,?_⟩
  · simp [S,Free]
  · simp [S,sums]
  · rintro ⟨R,h,x,hx⟩
    exact notMem_empty _ (h hx)

end AbelianFour.Stability.Joint
