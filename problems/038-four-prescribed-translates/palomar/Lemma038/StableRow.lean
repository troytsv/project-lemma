module

public import Lemma038.FourRectangle

@[expose] public section

/-! Local properties of a row. No equality hypothesis is used. -/
namespace AbelianFour.Stability
open AbelianTriple

variable {G : Type*} [AddCommGroup G]

/-- Each column in this row has at least one partner. -/
def Full (S T : Finset G) (x : G) : Prop :=
  ∀ i ∈ T, ∃ j ∈ T, i ≠ j ∧ x+(i-j) ∈ S

/-- Some column receives arrows from two other columns. -/
def Fork (S T : Finset G) (x : G) : Prop :=
  ∃ i j k d, Four T i j k d ∧ x+(j-i) ∈ S ∧ x+(k-i) ∈ S

/-- Ordered differences of distinct shifts do not repeat. -/
def Separate (T : Finset G) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, i ≠ j → i-j = k-l → i=k ∧ j=l

/-- Unique partner at a column, with the partner explicitly named. -/
def Sole (S T : Finset G) (x i j : G) : Prop :=
  i ≠ j ∧ x+(i-j) ∈ S ∧ ∀ p ∈ T, i ≠ p → x+(i-p) ∈ S → p=j

/-- Unique incoming arrow at j. The arrow itself will be given separately. -/
def OnlyIn (S T : Finset G) (x i j : G) : Prop :=
  ∀ p ∈ T, p ≠ j → x+(p-j) ∈ S → p=i

/-- A four-cycle at x, charged to the other row y of x+q.
    The other pair of labels has no arrow in either direction at y. -/
def Direct (S T : Finset G) (y p x : G) : Prop :=
  ∃ q k l, Four T q p k l ∧
    x = y+(p-q) ∧ Sole S T y p q ∧ OnlyIn S T y p q ∧
    y+(k-l) ∉ S ∧ y+(l-k) ∉ S ∧
    x+(p-k) ∈ S ∧ x+(k-l) ∈ S ∧ x+(l-q) ∈ S ∧ ¬ Fork S T x

end AbelianFour.Stability
