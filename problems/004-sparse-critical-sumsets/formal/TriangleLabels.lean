import Specification
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Tactic.Abel

open Finset Function
open scoped Pointwise

namespace SparseTriangle

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def vertexLeft (B : Finset G) := -B
def vertexMiddle (B : Finset G) := B - B

private def label (B : Finset G) :
    (↥B × ↥B) ↪ (↥(vertexLeft B) × ↥(vertexMiddle B) × ↥(SparseSpec.reflected B)) where
  toFun q :=
    (⟨-q.1.val, by simp [vertexLeft]⟩,
     ⟨q.2.val - q.1.val, Finset.sub_mem_sub q.2.property q.1.property⟩,
     ⟨q.2.val + q.2.val - q.1.val, mem_image.mpr
       ⟨(q.2.val, q.1.val), mem_product.mpr ⟨q.2.property, q.1.property⟩, rfl⟩⟩)
  inj' := by
    intro q r h
    have h₁ := congrArg (fun v => v.1.val) h
    have h₂ := congrArg (fun v => v.2.1.val) h
    change -q.1.val = -r.1.val at h₁
    change q.2.val - q.1.val = r.2.val - r.1.val at h₂
    have hx : q.1.val = r.1.val := neg_injective h₁
    exact Prod.ext (Subtype.ext hx) (Subtype.ext ((sub_left_inj).1 (hx ▸ h₂)))

def indices (B : Finset G) :
    Finset (↥(vertexLeft B) × ↥(vertexMiddle B) × ↥(SparseSpec.reflected B)) :=
  univ.map (label B)

theorem card_indices (B : Finset G) : (indices B).card = B.card * B.card := by
  simp [indices]

private lemma coordinates (B : Finset G) {a : ↥(vertexLeft B)} {b : ↥(vertexMiddle B)}
    {c : ↥(SparseSpec.reflected B)} (h : (a, b, c) ∈ indices B) :
    b.val - a.val ∈ B ∧ c.val - b.val = b.val - a.val := by
  obtain ⟨⟨x, y⟩, -, hq⟩ := mem_map.mp h
  cases hq
  change y.val - x.val - -x.val ∈ B ∧
    y.val + y.val - x.val - (y.val - x.val) = y.val - x.val - -x.val
  constructor
  · convert y.property using 1
    abel
  · abel

theorem explicitDisjoint (B : Finset G) (hd : Injective (fun x : G => x + x)) :
    SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint (indices B) where
  inj₀ := by
    intro a b c a' h h'
    exact Subtype.ext (sub_right_inj.mp ((coordinates B h).2.symm.trans (coordinates B h').2))
  inj₁ := by
    intro a b c b' h h'
    have summed (m : G) (hm : c.val - m = m - a.val) :
        m + m = a.val + c.val := by
      calc
        m + m = (m - a.val) + m + a.val := by abel
        _ = a.val + c.val := by rw [← hm]; abel
    exact Subtype.ext (hd ((summed b.val (coordinates B h).2).trans
      (summed b'.val (coordinates B h').2).symm))
  inj₂ := by
    intro a b c c' h h'
    exact Subtype.ext (sub_left_inj.mp ((coordinates B h).2.trans (coordinates B h').2.symm))

theorem noAccidental (B : Finset G) (hB : SparseSpec.progressionFree B) :
    SimpleGraph.TripartiteFromTriangles.NoAccidental (indices B) where
  eq_or_eq_or_eq := by
    intro a a' b b' c c' h₁ h₂ h₃
    obtain ⟨hb₁, e₁⟩ := coordinates B h₁
    obtain ⟨hb₂, e₂⟩ := coordinates B h₂
    obtain ⟨hb₃, -⟩ := coordinates B h₃
    have eq₂ : b'.val - a.val + (b'.val - a.val) =
        (b.val - a.val) + (b.val - a'.val) := by
      calc
        _ = b'.val - a.val + (c.val - b'.val) := congrArg (_ + ·) e₂.symm
        _ = b.val - a.val + (c.val - b.val) := by abel
        _ = _ := congrArg (_ + ·) e₁
    have d_zero : (b'.val - a.val) - (b.val - a.val) = 0 :=
      hB _ hb₃ _ (by
          convert hb₂ using 1
          abel)
        (by
          convert hb₁ using 1
          calc
            _ = (b'.val - a.val + (b'.val - a.val)) - (b.val - a.val) := by abel
            _ = _ := by rw [eq₂]; abel)
    exact Or.inr (Or.inl (Subtype.ext ((sub_left_inj).1 (sub_eq_zero.mp d_zero)).symm))

end SparseTriangle
