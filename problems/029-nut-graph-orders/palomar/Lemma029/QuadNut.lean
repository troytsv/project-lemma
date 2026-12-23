module

public import Lemma029.QuadRows

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Quad

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {R : Rel X} {S : Rel Y} {r s : ℝ}

def balance (X Y : Type) [Fintype X] [Fintype Y] (r s : ℝ) :=
  160*(Fintype.card X:ℝ)*Fintype.card Y = 1500*r*s

theorem firstConstant (m t : ℝ) (hm : 0<m) (hr : 0<r) (hs : 0<s) (eq : 160*m*t=1500*r*s)
    (x : L → ℝ) (y : Q → ℝ)
    (u : ∀ i, r*A x i + t*C y i = 0)
    (v : ∀ j, s*B y j + m*T x j = 0) (i j : L) : x i = x j := by
  let d := 7*r*s-3*m*t
  let k := -(r*s*((∑ j, C y j)/2+3*(∑ j, y j)) + m*r*(∑ j, x j))
  have w (l : L) : d*C y l + (15*m*r)*x l = k := by
    have e : s*C (B y) l + m*C (T x) l = 0 := by
      have a := linear flag (B y) (T x) s m l
      rw [show (fun z => s*B y z + m*T x z) = fun _ => 0 from funext v] at a
      exact a.symm.trans ((cval 0 l).trans (mul_zero _))
    rw [ct] at e
    unfold d k
    linear_combination r*e - (r*s/2)*(cb y l) - 3*m*(u l)
  have aw (l : L) : d*(3*C y l + 2*(∑ p, y p)) + (15*m*r)*A x l = 20*k := by
    rw [← ac]
    have e := linear meet (C y) x d (15*m*r) l
    rw [show (fun z => d*C y z + 15*m*r*x z) = fun _ => k from funext w] at e
    exact e.symm.trans (aval k l)
  have nz : 3*d - 15*m*t ≠ 0 := by
    unfold d
    have h := mul_pos hr hs
    linarith
  have same : C y i = C y j := by
    apply mul_left_cancel₀ nz
    linear_combination aw i - aw j - 15*m*(u i-u j)
  have h : 15*m*r ≠ 0 := by positivity
  apply mul_left_cancel₀ h
  linear_combination w i - w j - d*same

theorem secondConstant (m c : ℝ) (hs : 0 < s) (y : Q → ℝ)
    (w : ∀ p, s*B y p + m*T (fun _ => c) p = 0) (i j : Q) : y i = y j := by
  have h (l : Q) : row (rel close) y l = row (rel close) (fun _ => B y i/75) l := by
    rw [asRow]
    change B y l = B (fun _ => B y i/75) l
    rw [bval,mul_div_cancel₀ _ (by norm_num : (75:ℝ) ≠ 0)]
    have a := w l; have b := w i
    rw [tval] at a b
    exact mul_left_cancel₀ hs.ne' (add_right_cancel (a.trans b.symm))
  exact (eqRow goodB.inj h i).trans (eqRow goodB.inj h j).symm

def profile (X Y : Type) [Fintype Y] (r : ℝ) : V X Y → ℝ :=
  extend X Y (fun _ => -16*(Fintype.card Y:ℝ)) (fun _ => 20*r)

theorem profileZero (F : Good R r) (H : Good S s) (bal : balance X Y r s) :
    Nut19.InAdjKernel (graph F H) (profile X Y r) := by
  intro v
  change row (graph F H).Adj (profile X Y r) v = 0
  rcases v with ⟨i,a⟩|⟨p,b⟩
  · rw [profile,lineEq,aval,cval]
    ring
  · rw [profile,formEq,bval,tval]
    unfold balance at bal
    linear_combination -bal

theorem nut [Nonempty X] [Nonempty Y] (F : Good R r) (H : Good S s) (bal : balance X Y r s) :
    Nut19.IsNut (graph F H) := by
  refine ⟨inferInstance,profile X Y r,?_,?_⟩
  · rintro (⟨i,u⟩|⟨p,v⟩)
    · change -16*(Fintype.card Y:ℝ) ≠ 0
      exact mul_ne_zero (by norm_num) (by positivity)
    · exact (mul_pos (by norm_num : (0:ℝ)<20) F.pos).ne'
  intro f
  constructor
  · intro h
    obtain ⟨x,y,rfl⟩ := flatten F H f h
    obtain ⟨a⟩ := ‹Nonempty X›
    obtain ⟨b⟩ := ‹Nonempty Y›
    have pt (i : L) := (lineEq F H x y i a).symm.trans (h (.inl (i,a)))
    have pa (p : Q) := (formEq F H x y p b).symm.trans (h (.inr (p,b)))
    have fx : x = fun _ => x 0 :=
      funext (fun l => firstConstant _ _ (by positivity : 0 < (Fintype.card X:ℝ)) F.pos H.pos bal x y pt pa l 0)
    rw [fx] at pa
    have fy : y = fun _ => y 0 := funext (fun q => secondConstant _ _ H.pos _ pa q 0)
    have d := pt 0
    rw [fx,fy,aval,cval] at d
    have ne := (mul_pos (by norm_num : (0:ℝ)<20) F.pos).ne'
    refine ⟨y 0 / (20*r),?_⟩
    rw [fx,fy]
    rintro (⟨k,u⟩|⟨q,v⟩)
    · change x 0 = y 0 / (20*r) * (-16*(Fintype.card Y:ℝ))
      rw [div_mul_eq_mul_div,eq_div_iff ne]
      linarith
    · exact (div_mul_cancel₀ (y 0) ne).symm
  · rintro ⟨c,h⟩ v
    change row (graph F H).Adj f v = 0
    rw [funext h,factor]
    exact mul_eq_zero_of_right c (profileZero F H bal v)
end Quad

end NutInc
