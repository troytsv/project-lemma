module

public import Lemma029.QuadBridge
public import Lemma029.Bases

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Quad

abbrev A := applyB meet
abbrev B := applyB close
abbrev C := applyB flag
abbrev T := applyB (flip flag)

theorem asRow {X : Type} [Fintype X] (U : X → X → Bool) :
    row (rel U) = applyB U := by
  funext f i
  apply sum_congr rfl
  intro j _
  cases e : U i j <;> simp [rel,e]

theorem linear {X Y : Type} [Fintype Y] (U : X → Y → Bool) (f g : Y → ℝ)
    (r s : ℝ) (i : X) :
    applyB U (fun j => r*f j + s*g j) i = r*applyB U f i + s*applyB U g i := by
  simp only [matrix,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro _ _;ring

theorem scale {X Y : Type} [Fintype Y] (U : X → Y → Bool) (f : Y → ℝ)
    (r : ℝ) (i : X) : applyB U (fun j => r*f j) i = r*applyB U f i := by
  simp only [matrix,mul_sum]
  apply sum_congr rfl
  intro _ _;ring

theorem cval (z : ℝ) (i : L) : C (fun _ => z) i = 16*z := by
  rw [C,total,xdiag];norm_num
theorem tval (z : ℝ) (i : Q) : T (fun _ => z) i = 10*z := by
  rw [T,total,ydiag];norm_num

theorem ct (f : L → ℝ) (i : L) :
    C (T f) i = (∑ j, f j) + 15*f i + 3*A f i := by
  rw [C,T,dual,A,matrix,mul_sum]
  conv_rhs => lhs; rhs; rw [← Fintype.sum_ite_eq i (fun j => 15*f j)]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : i=j
  · subst j; norm_num [coeff,meet,xdiag]; ring
  rcases xoff i j e with h|h <;> norm_num [h,coeff,meet,e]; ring

theorem tc (f : Q → ℝ) (i : Q) : T (C f) i = 10*f i + 2*B f i := by
  change applyB (flip flag) (applyB (flip (flip flag)) f) i = _
  rw [dual,B,matrix,mul_sum]
  conv_rhs => lhs; rw [← Fintype.sum_ite_eq i (fun j => 10*f j)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : i=j
  · subst j; norm_num [coeff,close,ydiag]
  rcases yoff i j e with h|h <;> norm_num [h,coeff,close,e]

theorem ac (f : Q → ℝ) (i : L) :
    A (C f) i = 3*C f i + 2*(∑ j, f j) := by
  rw [A,C,composition,matrix,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [along_real];ring

theorem cb (f : Q → ℝ) (i : L) :
    10*C f i + 2*C (B f) i = (∑ j, C f j) + 15*C f i +
      3*(3*C f i + 2*(∑ j, f j)) := by
  have g := ct (C f) i
  rw [ac,show T (C f) = fun j => 10*f j + 2*B f j from funext (tc f)] at g
  exact (linear flag f (B f) 10 2 i).symm.trans g

theorem aval (z : ℝ) (i : L) : A (fun _ => z) i = 20*z := by
  have e := ct (fun _ => z) i
  rw [funext (tval z),cval,sum_const,card_univ,nsmul_eq_mul] at e
  norm_num [L] at e; linarith

theorem bval (z : ℝ) (i : Q) : B (fun _ => z) i = 75*z := by
  have e := tc (fun _ => z) i
  rw [funext (cval z),tval] at e; linarith

theorem noX (x : L) : ¬rel meet x x := by simp [rel,meet,xdiag]
theorem noY (y : Q) : ¬rel close y y := by simp [rel,close,ydiag]

theorem goodA : Good (rel meet) 20 := by
  have reg : regular (rel meet) 20 := fun i => by rw [asRow]; exact (aval 1 i).trans (mul_one _)
  refine ⟨fun i j h => (meet_sym i j).symm.trans h,by norm_num,?_,reg,?_⟩
  · intro i j k l h m
    obtain ⟨a,ai,aj⟩ := onX h
    obtain ⟨b,bk,bl⟩ := onX m
    exact ⟨(a.mul b.inv).x,fun x y => by rw [rel,rel,(a.mul b.inv).line],
      b.x.symm_apply_eq.mpr (ai.trans bk.symm),b.x.symm_apply_eq.mpr (aj.trans bl.symm)⟩
  apply faithfulOfConst reg (by norm_num)
  intro f h i j
  rw [asRow] at h
  change ∀ x, A f x = 0 at h
  have u : C (T f) = fun x => 1*(∑ y, f y) + 15*f x := by
    funext x; rw [ct,h x];ring
  have r (x : L) := ac (T f) x
  have e := r i
  have d := r j
  rw [u] at e d
  have w (z : L) : A (fun x => 1*(∑ y, f y) + 15*f x) z = 1*A (fun _ => ∑ y, f y) z + 15*A f z :=
    linear _ (fun _ => ∑ y, f y) f 1 15 z
  rw [w,aval,h] at e d
  linarith

theorem goodB : Good (rel close) 75 := by
  have reg : regular (rel close) 75 := fun i => by rw [asRow]; exact (bval 1 i).trans (mul_one _)
  refine ⟨fun i j h => (close_sym i j).symm.trans h,by norm_num,?_,reg,?_⟩
  · intro i j k l h m
    obtain ⟨a,ai,aj⟩ := onY h
    obtain ⟨b,bk,bl⟩ := onY m
    exact ⟨(a.mul b.inv).y,fun x y => by rw [rel,rel,(a.mul b.inv).form],
      b.y.symm_apply_eq.mpr (ai.trans bk.symm),b.y.symm_apply_eq.mpr (aj.trans bl.symm)⟩
  apply faithfulOfConst reg (by norm_num)
  intro f h i j
  rw [asRow] at h
  change ∀ x, B f x = 0 at h
  have g : B f = fun _ => 0 := funext h
  have flat : C f = fun _ => C f 0 := by
    funext x
    have u := cb f x
    have v := cb f 0
    rw [g,cval] at u v
    linarith
  have a := tc f i
  have b := tc f j
  rw [flat,tval,h] at a b
  linarith
end Quad

end NutInc
