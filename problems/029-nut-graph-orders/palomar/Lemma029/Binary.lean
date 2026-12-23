module

public import Lemma029.Family

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Binary
abbrev Bit := ZMod 2

def iw (x : Bit) : ℤ := if x=0 then 1 else -1
def weight (x : Bit) : ℝ := iw x

variable {A B : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
variable {Q : A → Bit} {P : B → Bit} {r s : ℝ}

theorem wmul (x y : Bit) : weight (x+y) = weight x * weight y := by
  have e : ∀ x y, iw (x+y) = iw x * iw y := by decide +kernel
  rw [weight,weight,weight,e,Int.cast_mul]

/-- A binary quadratic form, with its signed row sum and orthogonality. -/
structure Form (Q : A → Bit) (r : ℝ) : Prop where
  base : Q 0 = 0
  two : ∀ x, x+x = (0:A)
  quad : ∀ x y z, Q (x+y+z) + Q (x+y) =
    (Q (x+z) + Q x) + (Q (y+z) + Q y) + Q z
  mass : (∑ x, weight (Q x)) = r
  dot : ∀ i j, (∑ x, weight (Q (x+i)) * weight (Q (x+j))) =
    if i=j then (Fintype.card A:ℝ) else 0

def plus (Q : A → Bit) (P : B → Bit) (x : A × B) : Bit := Q x.1 + P x.2

theorem combine (h : Form Q r) (g : Form P s) : Form (plus Q P) (r*s) := by
  refine ⟨by simp [plus,h.base,g.base],?_,?_,?_,?_⟩
  · intro x; exact Prod.ext (h.two _) (g.two _)
  · rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩
    simp only [plus,Prod.fst_add,Prod.snd_add]
    linear_combination h.quad a b c + g.quad x y z
  · simp only [Fintype.sum_prod_type,plus,wmul,← mul_sum,← sum_mul,h.mass,g.mass]
  · rintro ⟨a,x⟩ ⟨b,y⟩
    simp only [Fintype.sum_prod_type,plus,Prod.fst_add,Prod.snd_add,wmul]
    simp only [show ∀ i : A, ∀ j : B, (weight (Q (i+a))*weight (P (j+x)))*(weight (Q (i+b))*weight (P (j+y))) =
      (weight (Q (i+a))*weight (Q (i+b)))*(weight (P (j+x))*weight (P (j+y))) from fun _ _ => by ring]
    simp only [← mul_sum,← sum_mul,h.dot,g.dot]
    by_cases ab : a=b <;> by_cases xy : x=y <;> simp [ab,xy,Fintype.card_prod]

abbrev Plane := Bit × Bit

def elliptic (z : Plane) : Bit := if z=0 then 0 else 1
def hyperbolic (z : Plane) : Bit := z.1 * z.2

private theorem planeCard : Fintype.card Plane = 4 := by simp [Plane,Bit,ZMod.card]

private theorem liftMass (Q : Plane → Bit) (r : ℤ) (h : (∑ x, iw (Q x)) = r) :
    (∑ x, weight (Q x)) = r := by
  simp only [weight,← Int.cast_sum,h]

private theorem liftDot (Q : Plane → Bit)
    (h : ∀ i j, (∑ x, iw (Q (x+i)) * iw (Q (x+j))) = if i=j then 4 else 0) (i j : Plane) :
    (∑ x, weight (Q (x+i)) * weight (Q (x+j))) = @ite ℝ (i=j) (Classical.propDecidable _) (Fintype.card Plane:ℝ) 0 := by
  have e := congrArg (fun z : ℤ => (z:ℝ)) (h i j)
  by_cases ne : i=j <;> simpa [ne,planeCard,weight] using e

theorem minusOne : Form elliptic (-2) := by
  refine ⟨by decide,by decide +kernel,by decide +kernel,?_,liftDot elliptic (by decide +kernel)⟩
  simpa using liftMass elliptic (-2) (by decide +kernel)

theorem plusOne : Form hyperbolic 2 := by
  refine ⟨by decide,by decide +kernel,by decide +kernel,?_,liftDot hyperbolic (by decide +kernel)⟩
  simpa using liftMass hyperbolic 2 (by decide +kernel)

theorem existsForm (h : ℕ) :
    ∃ (A : Type) (_ : AddCommGroup A) (f : Fintype A) (Q : A → Bit),
      @Fintype.card A f = (2^(h+1))^2 ∧ Form Q (-(2:ℝ)^(h+1)) := by
  induction h with
  | zero => exact ⟨Plane,inferInstance,inferInstance,elliptic,planeCard,by simpa using minusOne⟩
  | succ h ih =>
    obtain ⟨T,u,f,q,c,g⟩ := ih
    refine ⟨T × Plane,inferInstance,inferInstance,plus q hyperbolic,?_,?_⟩
    · rw [Fintype.card_prod,planeCard,c,pow_succ 2 (h+1)]; ring
    · rw [pow_succ,← neg_mul]; exact combine g plusOne

end Binary

end NutInc
