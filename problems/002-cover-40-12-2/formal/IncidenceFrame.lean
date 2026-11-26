import Frame
import Incidence

namespace CoverForty.Incidence
open Finset
noncomputable section

def bit (B : Blocks) (x : Point) (i : Block) : ℝ := if i ∈ row B x then 1 else 0
def centered (B : Blocks) (x : Point) (i : Block) : ℝ := bit B x i - rank B x / 15
def kernel (B : Blocks) (x y : Point) : ℝ := hits B x y - (rank B x : ℝ)*rank B y/15

theorem bit_sum (B : Blocks) (x : Point) : ∑ i, bit B x i = rank B x := by
  simp [bit,rank]
theorem centered_sum (B : Blocks) (x : Point) : ∑ i, centered B x i = 0 := by
  simp [centered,sum_sub_distrib,bit_sum]; ring
theorem dot_eq (B : Blocks) (x y : Point) : ∑ i, centered B x i * centered B y i = kernel B x y := by
  have both (i : Block) : bit B x i * bit B y i =
      (if i ∈ row B x ∩ row B y then (1:ℝ) else 0) := by
    by_cases a : i ∈ row B x <;> by_cases b : i ∈ row B y <;> simp [bit,a,b]
  simp only [centered,sub_mul,mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, both,
    bit_sum,sum_ite_mem,sum_const,card_univ,Fintype.card_fin, univ_inter,nsmul_eq_mul]
  simp [kernel,hits]; ring

theorem kernel_diag (B : Blocks) (x : Point) : kernel B x x = rank B x - (rank B x:ℝ)^2/15 := by
  simp [kernel,hits,rank,pow_two]
theorem kernel_symm (B : Blocks) (x y : Point) : kernel B x y = kernel B y x := by
  simp only [kernel,hits,inter_comm (row B x),mul_comm ((rank B x):ℝ)]

def moment (B : Blocks) (L H : Finset Point) : ℝ :=
  ∑ x ∈ L, ∑ y ∈ H, (kernel B x y)^2
theorem moment_symm (B : Blocks) (L H : Finset Point) : moment B L H = moment B H L := by
  unfold moment
  rw [sum_comm]
  exact sum_congr rfl (fun y _ => sum_congr rfl (fun x _ => by rw [kernel_symm]))

theorem joint_frame_with (weight : ℝ) (B : Blocks) (L H : Finset Point)
    (lr : ∀ x ∈ L, rank B x = 4) (hr : ∀ x ∈ H, rank B x = 5) :
    (44/15*L.card + weight*(10/3)*H.card : ℝ)^2 ≤
      14*(moment B L L + 2*weight*moment B L H + weight^2*moment B H H) := by
  classical
  let pts : (↥L ⊕ ↥H) → Point := Sum.elim Subtype.val Subtype.val
  let w : (↥L ⊕ ↥H) → ℝ := Sum.elim (fun _ => 1) (fun _ => weight)
  have f := CoverForty.weighted_frame w (fun a => centered B (pts a))
    (fun a => centered_sum B (pts a))
  have sq (x : Point) : ∑ i, (centered B x i)^2 = kernel B x x := by
    simpa only [pow_two] using dot_eq B x x
  simp_rw [sq,dot_eq] at f
  have a (x : ↥L) : kernel B x x = 44/15 := by rw [kernel_diag,lr x x.2]; norm_num
  have b (x : ↥H) : kernel B x x = 10/3 := by rw [kernel_diag,hr x x.2]; norm_num
  simp only [Fintype.sum_sum_type,pts,w,Sum.elim_inl,Sum.elim_inr,one_mul,mul_one,a,b,
    sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at f
  have submoment (U V : Finset Point) :
      (∑ x : ↥U, ∑ y : ↥V, (kernel B x y)^2) = moment B U V := by
    unfold moment
    calc
      _ = ∑ x : ↥U, ∑ y ∈ V, (kernel B x y)^2 :=
        sum_congr rfl fun x _ => sum_coe_sort V (fun y => (kernel B x y)^2)
      _ = _ := sum_coe_sort U (fun x => ∑ y ∈ V, (kernel B x y)^2)
  simp only [sum_add_distrib, ← mul_sum,submoment] at f
  rw [moment_symm B H L] at f
  convert f using 1 <;> ring

theorem joint_frame (B : Blocks) (L H : Finset Point)
    (lr : ∀ x ∈ L, rank B x = 4) (hr : ∀ x ∈ H, rank B x = 5) :
    (44/15*L.card + 13/21*H.card : ℝ)^2 ≤
      14*(moment B L L + 2*(13/70)*moment B L H + (13/70)^2*moment B H H) := by
  convert joint_frame_with (13/70) B L H lr hr using 1; ring


def bonus (B : Blocks) (x y : Point) : ℕ :=
  (if excess B x y = 2 then 2 else 0) + (if excess B x y = 3 then 6 else 0)
def totalBonus (B : Blocks) : ℕ := ∑ x ∈ low B, ∑ y ∈ (low B).erase x, bonus B x y

end
end CoverForty.Incidence
