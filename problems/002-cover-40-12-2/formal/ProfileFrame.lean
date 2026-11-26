import HighClasses
import ProjectedFrame

namespace CoverForty.Incidence
open Finset
noncomputable section

def ordinaryHigh (B : Blocks) := (highTypes B).filter (fun T => copies B T ≠ 5)
def saturatedHigh (B : Blocks) := (highTypes B).filter (fun T => copies B T = 5)

def profileDelta (k : ℕ) : ℝ := ((k:ℝ)/9) / (4-2*(k:ℝ)/3)
def profileLowDiag (k : ℕ) : ℝ := 44/15 - profileDelta k
def profileHighDiag (k : ℕ) : ℝ := 10/3 - 4*profileDelta k
def profileLowShift (k : ℕ) : ℝ := 1/15 + profileDelta k
def profileMixedShift (k : ℕ) : ℝ := 1/3 + 2*profileDelta k
def profileHighShift (k : ℕ) : ℝ := 2/3 + 4*profileDelta k

theorem saturatedHigh_card_le_four {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) :
    (saturatedHigh B).card ≤ 4 := by
  have hc := (twenty_partition cap cov n).1
  have sub : saturatedHigh B ⊆ highTypes B := filter_subset _ _
  have le := sum_le_sum_of_subset (f := copies B) sub
  have eq : ∑ T ∈ saturatedHigh B, copies B T = 5*(saturatedHigh B).card := by
    rw [sum_congr (s₁ := saturatedHigh B) rfl (g := fun _ => 5)
      (fun T hT => (mem_filter.mp hT).2)]
    simp [Nat.mul_comm]
  rw [eq,high_partition_mass,hc] at le
  omega

theorem profileDelta_eq (k : ℕ) : profileDelta k = k / (36 - 6*(k:ℝ)) := by
  rw [profileDelta,div_div]
  congr 1
  ring

private theorem profile_kernel_low {B : Blocks} (k : ℕ)
    {x y : Point} (rx : rank B x = 4) (ry : rank B y = 4) :
    projectedKernel B k x y = hits B x y - (1 + profileLowShift k) := by
  rw [projectedKernel,kernel,rx,ry,profileLowShift,profileDelta]
  ring

private theorem profile_kernel_mixed {B : Blocks} (cov : L14.CoversPairs B) (k : ℕ)
    {x y : Point} (rx : rank B x = 4) (ry : rank B y = 5) :
    projectedKernel B k x y = rowExcess (row B x) (row B y) - profileMixedShift k := by
  have e := (Nat.sub_add_cancel (positive_hits cov x y)).symm
  change hits B x y = rowExcess (row B x) (row B y) + 1 at e
  rw [projectedKernel,kernel,rx,ry,profileMixedShift,profileDelta,e]
  push_cast
  ring

private theorem profile_kernel_high {B : Blocks} (cov : L14.CoversPairs B) (k : ℕ)
    {x y : Point} (rx : rank B x = 5) (ry : rank B y = 5) :
    projectedKernel B k x y = rowExcess (row B x) (row B y) - profileHighShift k := by
  have e := (Nat.sub_add_cancel (positive_hits cov x y)).symm
  change hits B x y = rowExcess (row B x) (row B y) + 1 at e
  rw [projectedKernel,kernel,rx,ry,profileHighShift,profileDelta,e]
  push_cast
  ring

private theorem profile_kernel_symm (B : Blocks) (k : ℕ) (x y : Point) :
    projectedKernel B k x y = projectedKernel B k y x := by
  rw [projectedKernel,projectedKernel,kernel_symm B x y]
  ring

set_option maxHeartbeats 1200000 in
/-- Keep the physical low rows at unit weight and one representative of each
ordinary high type at its assigned weight. All energy terms are exact. -/
theorem profile_frame {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) (W : Finset Block → ℝ) :
    let k := (saturatedHigh B).card
    let H := ordinaryHigh B
    (20*profileLowDiag k + profileHighDiag k * ∑ T ∈ H, W T)^2 ≤
      (14-(k:ℝ)) * (
        (∑ x ∈ low B, ∑ y ∈ low B, ((hits B x y : ℝ)-(1 + profileLowShift k))^2) +
        2*(∑ T ∈ H, W T * ∑ x ∈ low B,
          ((rowExcess T (row B x) : ℝ)-profileMixedShift k)^2) +
        (∑ T ∈ H, (W T)^2*(profileHighDiag k)^2) +
        ∑ T ∈ H, ∑ S ∈ H.erase T, W T * W S *
          ((rowExcess T S : ℝ)-profileHighShift k)^2) := by
  classical
  let A := saturatedHigh B
  let H := ordinaryHigh B
  let k := A.card
  let L := low B
  change (20*profileLowDiag k + profileHighDiag k * ∑ T ∈ H, W T)^2 ≤ _
  have hk : k ≤ 4 := saturatedHigh_card_le_four (fun i => (full i).le) cov n
  have chooseRep (T : Finset Block) (hT : T ∈ highTypes B) :
      ∃ x ∈ five B, row B x = T := mem_image.mp hT
  let rep (T : Finset Block) (hT : T ∈ highTypes B) := (chooseRep T hT).choose
  have repRank (T : Finset Block) (hT : T ∈ highTypes B) : rank B (rep T hT) = 5 :=
    (mem_filter.mp (chooseRep T hT).choose_spec.1).2
  have repRow (T : Finset Block) (hT : T ∈ highTypes B) : row B (rep T hT) = T :=
    (chooseRep T hT).choose_spec.2
  let index : ↥A ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let anchorType (i : Fin k) : ↥A := index.symm i
  let anchor (i : Fin k) := rep (anchorType i) (mem_filter.mp (anchorType i).2).1
  let high (T : ↥H) := rep T (mem_filter.mp T.2).1
  have anchorRow (i : Fin k) : row B (anchor i) = anchorType i :=
    repRow _ (mem_filter.mp (anchorType i).2).1
  have highRow (T : ↥H) : row B (high T) = T := repRow _ (mem_filter.mp T.2).1
  have lr (x : ↥L) : rank B x = 4 := (mem_filter.mp x.2).2
  have ar (i : Fin k) : rank B (anchor i) = 5 := repRank _ (mem_filter.mp (anchorType i).2).1
  have hr (T : ↥H) : rank B (high T) = 5 := repRank _ (mem_filter.mp T.2).1
  have unit (i : Fin k) (x : Point) (ne : row B x ≠ anchorType i) :
      hits B x (anchor i) = 1 := by
    obtain ⟨member,sat⟩ := mem_filter.mp (anchorType i).2
    have one := saturated_unit_hit full cov n member sat ne
    simpa only [hits,anchorRow,inter_comm (row B x)] using one
  have ah (i j : Fin k) (ne : i ≠ j) : hits B (anchor i) (anchor j) = 1 := by
    apply unit j
    rw [anchorRow]
    intro eq
    exact ne (index.symm.injective (Subtype.ext eq))
  have lh (x : ↥L) (i : Fin k) : hits B x (anchor i) = 1 := by
    apply unit i
    intro eq
    have same : rank B x = rank B (anchor i) := by
      change (row B x).card = (row B (anchor i)).card
      rw [eq,anchorRow]
    have := lr x
    have := ar i
    omega
  have mh (T : ↥H) (i : Fin k) : hits B (high T) (anchor i) = 1 := by
    apply unit i
    rw [highRow]
    intro eq
    exact (mem_filter.mp T.2).2 (eq ▸ (mem_filter.mp (anchorType i).2).2)
  let pts : (↥L ⊕ ↥H) → Point := Sum.elim Subtype.val high
  let wt : (↥L ⊕ ↥H) → ℝ := Sum.elim (fun _ => 1) (fun T => W T)
  have pmeet (x : ↥L ⊕ ↥H) (i : Fin k) : hits B (pts x) (anchor i) = 1 := by
    rcases x with x | T
    · exact lh x i
    · exact mh T i
  have frame := weighted_projected_frame hk anchor ar ah pts pmeet wt
  have dl (x : ↥L) : projectedKernel B k x x = profileLowDiag k := by
    rw [projectedKernel,kernel_diag,lr,profileLowDiag,profileDelta]
    push_cast
    ring
  have dh (T : ↥H) : projectedKernel B k (high T) (high T) = profileHighDiag k := by
    rw [projectedKernel,kernel_diag,hr,profileHighDiag,profileDelta]
    push_cast
    ring
  have ll (x y : ↥L) : projectedKernel B k x y = hits B x y - (1 + profileLowShift k) :=
    profile_kernel_low k (lr x) (lr y)
  have ml (x : ↥L) (T : ↥H) :
      projectedKernel B k x (high T) = rowExcess T (row B x) - profileMixedShift k := by
    rw [profile_kernel_mixed cov k (lr x) (hr T),highRow]
    simp only [rowExcess,inter_comm (row B x)]
  have lm (T : ↥H) (x : ↥L) :
      projectedKernel B k (high T) x = rowExcess T (row B x) - profileMixedShift k :=
    (profile_kernel_symm B k _ _).trans (ml x T)
  have gh (T S : ↥H) :
      projectedKernel B k (high T) (high S) = rowExcess T S - profileHighShift k := by
    rw [profile_kernel_high cov k (hr T) (hr S),highRow,highRow]
  have tSum : (∑ T : ↥H, W T * profileHighDiag k) =
      profileHighDiag k * ∑ T ∈ H, W T := by
    rw [sum_coe_sort H (fun T => W T * profileHighDiag k),← sum_mul,mul_comm]
  have lSum : (∑ x : ↥L, ∑ y : ↥L, ((hits B x y : ℝ)-(1 + profileLowShift k))^2) =
        ∑ x ∈ L, ∑ y ∈ L, ((hits B x y : ℝ)-(1 + profileLowShift k))^2 := by
    calc
      _ = ∑ x : ↥L, ∑ y ∈ L, ((hits B x y : ℝ)-(1 + profileLowShift k))^2 :=
        sum_congr rfl fun x _ => sum_coe_sort L (fun y => ((hits B x y : ℝ)-(1 + profileLowShift k))^2)
      _ = _ := sum_coe_sort L (fun x => ∑ y ∈ L, ((hits B x y : ℝ)-(1 + profileLowShift k))^2)
  have mSum : (∑ T : ↥H, ∑ x : ↥L, W T *
      ((rowExcess T (row B x) : ℝ)-profileMixedShift k)^2) =
      ∑ T ∈ H, W T * ∑ x ∈ L, ((rowExcess T (row B x) : ℝ)-profileMixedShift k)^2 := by
    simp_rw [← mul_sum]
    calc
      _ = ∑ T : ↥H, W T * ∑ x ∈ L, ((rowExcess T (row B x) : ℝ)-profileMixedShift k)^2 := by
        apply sum_congr rfl
        intro T _
        rw [sum_coe_sort L (fun x => ((rowExcess T (row B x) : ℝ)-profileMixedShift k)^2)]
      _ = _ := sum_coe_sort H (fun T => W T * ∑ x ∈ L,
        ((rowExcess T (row B x) : ℝ)-profileMixedShift k)^2)
  have gSum : (∑ T : ↥H, ∑ S : ↥H, W T * W S *
      ((rowExcess T S : ℝ)-profileHighShift k)^2) =
      (∑ T ∈ H, (W T)^2*(profileHighDiag k)^2) +
        ∑ T ∈ H, ∑ S ∈ H.erase T, W T * W S *
          ((rowExcess T S : ℝ)-profileHighShift k)^2 := by
    calc
      _ = ∑ T : ↥H, ∑ S ∈ H, W T * W S * ((rowExcess T S : ℝ)-profileHighShift k)^2 :=
        sum_congr rfl fun T _ => sum_coe_sort H
          (fun S => W T * W S * ((rowExcess T S : ℝ)-profileHighShift k)^2)
      _ = ∑ T : ↥H, ((∑ S ∈ H.erase T, W T * W S *
            ((rowExcess T S : ℝ)-profileHighShift k)^2) + (W T)^2*(profileHighDiag k)^2) := by
        apply sum_congr rfl
        intro T _
        rw [← sum_erase_add (s := H) (f := fun S => W T * W S *
          ((rowExcess T S : ℝ)-profileHighShift k)^2) T.2,← gh T T,dh]
        ring
      _ = _ := by
        simp only [sum_add_distrib]
        rw [sum_coe_sort H (fun T => ∑ S ∈ H.erase T,
          W T * W S * ((rowExcess T S : ℝ)-profileHighShift k)^2),
          sum_coe_sort H (fun T => (W T)^2*(profileHighDiag k)^2),add_comm]
  simp only [Fintype.sum_sum_type,wt,pts,Sum.elim_inl,Sum.elim_inr,one_mul,mul_one,dl,dh,
    ll,ml,lm,gh,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,sum_add_distrib] at frame
  rw [tSum,lSum,gSum,sum_comm (s := (univ : Finset ↥L)) (t := (univ : Finset ↥H)),mSum] at frame
  have cardL : L.card = 20 := n
  rw [cardL] at frame
  push_cast at frame
  convert frame using 1
  ring

#print axioms profile_frame
end
end CoverForty.Incidence
