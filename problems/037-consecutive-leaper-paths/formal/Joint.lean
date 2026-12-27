module

public import Density
public import Uniform

@[expose] public section
namespace Thin
open Filter Topology

variable {r n : ℕ}

theorem lengths (hr : 3≤r) (hn : 3*r+1≤n) :
    lengthOpen r n=pathLength r n ∧ lengthClosed r n=cycleLength r n := by
  obtain ⟨p,c⟩ := (uniform hr hn).1
  have x := maximum p.1 p.2
  have y := maximum c.1 c.2
  exact ⟨le_antisymm x.2.2 x.2.1,le_antisymm y.2.2 y.2.1⟩

theorem uniform_bounds (hr : 3≤r) (hn : 3*r+1≤n) :
    2*(r+1)*n ≤ lengthClosed r n + (2*r+2) ∧
    lengthClosed r n + 1 ≤ lengthOpen r n ∧ lengthOpen r n ≤ 2*(r+1)*n := by
  rw [(lengths hr hn).1,(lengths hr hn).2]
  have size := Nat.mul_le_mul_right n (show 4 ≤ 2*(r+1) by omega)
  unfold cycleLength pathLength
  dsimp only
  split_ifs <;> omega

theorem joint_estimate (hr : 3≤r) (hn : 3*r+1≤n)
    (v : ℕ) (h : v=lengthOpen r n ∨ v=lengthClosed r n) :
    2*((3*r+1)*n) < 3*v ∧ 3*v ≤ 2*((3*r+1)*n)+4*n := by
  obtain ⟨d,p,j⟩ := uniform_bounds hr hn
  have eq : 3*(2*(r+1)*n)=2*((3*r+1)*n)+4*n := by ring
  omega

theorem pairwise_density {u w f : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hw : ∀ᶠ i in atTop, 3*u i+1≤w i)
    (hf : ∀ i, f i=lengthOpen (u i) (w i) ∨ f i=lengthClosed (u i) (w i)) :
    Tendsto (fun i => (f i : ℝ)/↑((3*u i+1)*w i)) atTop (𝓝 (2/3)) := by
  let H (i : ℕ) := 3*u i+1
  have above : Tendsto (fun i => ((3*H i : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨k,hk⟩ := exists_nat_gt b
    filter_upwards [hu.eventually (eventually_ge_atTop k)] with i hi
    have h : k≤u i := hi
    exact hk.le.trans (Nat.cast_le.mpr (by unfold H;omega))
  have high : Tendsto (fun i => (2:ℝ)/3 + (4:ℝ)/↑(3*H i)) atTop (𝓝 (2/3)) := by
    have a : Tendsto (fun i => (4:ℝ)/↑(3*H i)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop above
    simpa only [add_zero] using (tendsto_const_nhds (x:=(2:ℝ)/3)).add a
  have sides : ∀ᶠ i in atTop,
      (2:ℝ)/3 ≤ (f i : ℝ)/↑(H i*w i) ∧
      (f i : ℝ)/↑(H i*w i) ≤ (2:ℝ)/3+(4:ℝ)/↑(3*H i) := by
    filter_upwards [hu.eventually (eventually_ge_atTop 3),hw] with i a b
    have small : 0<w i := by omega
    have wide : 0<H i*w i := Nat.mul_pos (by unfold H;omega) small
    have v := joint_estimate a b (f i) (hf i)
    have rep (x y z : ℕ) (p : 0<z) :
        (x : ℝ)/y=↑(x*z)/↑(y*z) := by
      rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (Nat.cast_pos.mpr p).ne']
    have two : (2:ℝ)/3 = ↑(2*(H i*w i):ℕ)/↑(3*(H i*w i):ℕ) := by
      simpa using rep 2 3 _ wide
    have four : (4:ℝ)/↑(3*H i : ℕ) = ↑(4*w i:ℕ)/↑(3*(H i*w i):ℕ) := by
      have g := rep 4 (3*H i) _ small
      rw [Nat.mul_assoc] at g
      simpa using g
    have me : (f i:ℝ)/↑(H i*w i) = ↑(3*f i:ℕ)/↑(3*(H i*w i):ℕ) := by
      rw [rep (f i) _ 3 (by decide),Nat.mul_comm (f i),Nat.mul_comm (H i*w i)]
    rw [two,four,me,←add_div,←Nat.cast_add]
    exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr v.1.le) (Nat.cast_nonneg _),
      div_le_div_of_nonneg_right (Nat.cast_le.mpr v.2) (Nat.cast_nonneg _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
    (sides.mono (fun _ k => k.1)) (sides.mono (fun _ k => k.2))

end Thin
