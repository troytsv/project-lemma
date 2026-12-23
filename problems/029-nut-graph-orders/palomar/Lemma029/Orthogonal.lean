module

public import Lemma029.PolarMoves
public import Lemma029.Labels

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc


/-- The orthogonal polar graph on singular points, in characteristic two. -/
theorem orthogonal (h m d : ℕ) (lo : 0<m)
    (v : (((2:ℝ)^(h+1))^2 - 2^(h+1))/2-1 = m)
    (w : (((2:ℝ)^(h+1))^2 - 2*2^(h+1)-8)/4 = d)
    (hi : 0<d) : realizes m d := by
  obtain ⟨A,g,f,Q,c,H⟩ := Binary.existsForm h
  have z := Binary.nodeSize H
  rw [c] at z
  push_cast at z
  have eq : Fintype.card (Binary.Node Q) = m := by
    exact_mod_cast (show (Fintype.card (Binary.Node Q):ℝ) = m by linarith)
  have pos := Fintype.card_pos_iff.mp (show 0<Fintype.card (Binary.Node Q) by omega)
  have big : 8 < (Fintype.card A:ℝ) + 2*(-(2:ℝ)^(h+1)) := by
    rw [c]; push_cast
    have : 0<(d:ℝ) := by positivity
    linarith
  refine ⟨Binary.Node Q,inferInstance,pos,eq,Binary.collinear Q,?_⟩
  have u := Binary.nodeGood H big
  rw [c] at u; push_cast at u
  convert u using 1
  linarith

def Label.o27 : Label :=
  ⟨27,10,orthogonal 2 27 10 (by decide) (by norm_num) (by norm_num) (by decide)⟩

def Label.o119 : Label :=
  ⟨119,54,orthogonal 3 119 54 (by decide) (by norm_num) (by norm_num) (by decide)⟩

end NutInc
