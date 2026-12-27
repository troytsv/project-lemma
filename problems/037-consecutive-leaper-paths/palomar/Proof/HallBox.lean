module

public import Proof.Tickets
public import Proof.Path
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Thin.Loss
open Fold

/-- Translate the product of two initial intervals onto the integer rectangle. -/
def rectEquiv (t u h w : Int) :
    (Fin h.toNat × Fin w.toNat) ≃ {x : Dot // rect t u h w x} where
  toFun z := ⟨(t + (z.1.val : Int), u + (z.2.val : Int)), by
    have h₁ := z.1.isLt
    have h₂ := z.2.isLt
    dsimp only [rect]
    omega⟩
  invFun z := (⟨(z.val.1-t).toNat, by
    have hz := z.property
    unfold rect at hz
    omega⟩, ⟨(z.val.2-u).toNat, by
    have hz := z.property
    unfold rect at hz
    omega⟩)
  left_inv z := by
    apply Prod.ext
    · apply Fin.ext
      change (t + (z.1.val : Int) - t).toNat = z.1.val
      omega
    · apply Fin.ext
      change (u + (z.2.val : Int) - u).toNat = z.2.val
      omega
  right_inv z := by
    have hz := z.property
    unfold rect at hz
    apply Subtype.ext
    apply Prod.ext
    · change t + ((z.val.1-t).toNat : Int) = z.val.1
      omega
    · change u + ((z.val.2-u).toNat : Int) = z.val.2
      omega

@[instance_reducible]
def rectFintype (t u h w : Int) : Fintype {x : Dot // rect t u h w x} :=
  Fintype.ofEquiv _ (rectEquiv t u h w)

theorem rectCard (t u h w : Int) [Fintype {x : Dot // rect t u h w x}] :
    Fintype.card {x : Dot // rect t u h w x} = h.toNat * w.toNat := by
  rw [← Fintype.card_congr (rectEquiv t u h w), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- Choosing one predecessor of each mark exhausts the second rectangle.
    The successor of a largest mark would then precede a still larger mark. -/
theorem hallBox (t u h w p q m n : Int) (f g : Fold.Dot → Int)
    (a : 0<h) (b : 0<w) (c : 0<m) (d : 0<n) (size : h*w=m*n)
    (inj : ∀ x y, rect t u h w x → rect t u h w y → f x=f y → x=y)
    (hit : ∀ x, rect t u h w x → ∀ s, ∃ y, rect p q m n y ∧ g y=f x+signed s) :
    False := by
  classical
  let P := {x : Dot // rect t u h w x}
  let Q := {x : Dot // rect p q m n x}
  let : Fintype P := rectFintype t u h w
  let : Fintype Q := rectFintype p q m n
  have equal : Fintype.card P = Fintype.card Q := by
    calc
      Fintype.card P = h.toNat * w.toNat := rectCard t u h w
      _ = m.toNat * n.toNat := by
        rw [← Int.toNat_mul a.le b.le, size, Int.toNat_mul c.le d.le]
      _ = Fintype.card Q := (rectCard p q m n).symm
  have predHit (x : P) : ∃ y : Q, g y.val = f x.val + (-1) := by
    obtain ⟨y, hy, ey⟩ := hit x.val x.property false
    exact ⟨⟨y, hy⟩, ey⟩
  choose pick value using predHit
  have one : Function.Injective pick := by
    intro x y e
    apply Subtype.ext
    apply inj x.val y.val x.property y.property
    have ex := value x
    rw [e, value y] at ex
    omega
  have onto := ((Fintype.bijective_iff_injective_and_card pick).mpr ⟨one, equal⟩).2
  let corner : P := ⟨(t,u), by dsimp only [rect]; omega⟩
  obtain ⟨x, _, largest⟩ := Finset.exists_max_image Finset.univ (fun x : P => f x.val)
    ⟨corner, Finset.mem_univ _⟩
  obtain ⟨z, hz, ez⟩ := hit x.val x.property true
  obtain ⟨y, ey⟩ := onto ⟨z, hz⟩
  have e := value y
  rw [ey] at e
  change g z = f y.val + (-1) at e
  change g z = f x.val + 1 at ez
  have bound := largest y (Finset.mem_univ _)
  change f y.val ≤ f x.val at bound
  omega

end Thin.Loss
