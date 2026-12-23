module

public import Lemma029.GrassAction
public import Lemma029.GrassCount
public import Lemma029.Labels

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Lines

def up (f : L → ℝ) (i : P) := ∑ l, c i l * f l
def down (g : P → ℝ) (l : L) := ∑ i, c i l * g i

theorem up_const (a : ℝ) (i : P) : up (fun _ => a) i = 15*a := by
  rw [up,← sum_mul,thru]

theorem down_const (a : ℝ) (l : L) : down (fun _ => a) l = 3*a := by
  rw [down,← sum_mul,col]

theorem up_down (g : P → ℝ) (i : P) : up (down g) i = ∑ j, g j + 14*g i := by
  unfold up down
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,points,add_mul,one_mul,sum_add_distrib,ite_mul,zero_mul,Fintype.sum_ite_eq]

theorem down_up (f : L → ℝ) (l : L) :
    down (up f) l = ∑ m, f m + 2*f l - row far f l := by
  unfold down up
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,lines,sub_mul,add_mul,one_mul,sum_add_distrib,sum_sub_distrib,ite_mul,
             zero_mul,Fintype.sum_ite_eq,row]

theorem reg : regular far 112 := by
  intro l
  have z := down_up (fun _ => 1) l
  rw [show up (fun _ => 1) = fun _ => 15 by funext i; rw [up_const,mul_one],
      down_const,sum_const,card_univ,cardL,nsmul_eq_mul] at z
  norm_num at z
  linarith

theorem faithful_far : faithful far := by
  apply faithfulOfConst reg (by norm_num)
  intro f e l m
  have z (i : P) : ∑ j, up f j + 14*up f i = 15*(∑ n, f n) + 2*up f i := by
    rw [← up_down]
    have h : down (up f) = fun l => (∑ n, f n) + 2*f l := by
      funext a; rw [down_up,e,sub_zero]
    rw [h]
    unfold up
    simp only [mul_add,sum_add_distrib,mul_left_comm (c _ _) (2:ℝ),← mul_sum,
      ← sum_mul,thru]
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by rw [cardP]; decide : 0 < Fintype.card P)
  have h : up f = fun _ => up f i := by funext j; linarith [z i,z j]
  have a := down_up f l
  have b := down_up f m
  rw [h,down_const,e] at a b
  linarith

theorem good : Good far 112 :=
  ⟨fun _ _ e => Disjoint.symm e, by norm_num,act,reg,faithful_far⟩

end Lines

def Label.lines155 : Label := ⟨155,112,Lines.L,inferInstance,
  Fintype.card_pos_iff.mp (by rw [Lines.cardL]; decide),Lines.cardL,Lines.far,
  by norm_num; exact Lines.good⟩
end NutInc
