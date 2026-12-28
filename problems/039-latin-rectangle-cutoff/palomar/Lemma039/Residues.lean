module

public import Lemma039.Angles
public import Lemma039.Grid

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

abbrev H (m : ℕ) := ZMod m × ZMod m

variable {m : ℕ}

def res (m : ℕ) (b : ℕ × ℕ) : H m := (b.1,b.2)
def rep (b : H m) : ℕ × ℕ := (b.1.val,b.2.val)
def dot (b a : H m) := a.1*b.1 + a.2*b.2
def theta (b a : H m) : ℝ := arg (dot b a)

variable [NeZero m]

def L (m : ℕ) [NeZero m] : Finset (H m) :=
  univ.filter fun b => content m (rep b) = 1

omit [NeZero m] in
theorem rep_res {b : ℕ × ℕ} (hb : b ∈ box m) : rep (res m b) = b := by
  obtain ⟨hx,hy⟩ := mem_box.mp hb
  simp [res, rep, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem res_rep (b : H m) : res m (rep b) = b := by
  simp [res,rep]

theorem rep_mem_box (b : H m) : rep b ∈ box m :=
  mem_box.mpr ⟨ZMod.val_lt b.1, ZMod.val_lt b.2⟩

theorem mem_L {b : H m} : b ∈ L m ↔ content m (rep b) = 1 := by
  simp [L]

theorem rep_mem_prim {b : H m} : rep b ∈ prim m ↔ b ∈ L m := by
  simp only [mem_prim, rep_mem_box, mem_L, true_and]

theorem prim_sum {m : ℕ} [NeZero m] (f : H m → ℝ) :
    ∑ b ∈ prim m, f (res m b) = ∑ b ∈ L m, f b := by
  apply sum_bij' (fun b _ => res m b) (fun b _ => rep b)
  · intro b hb
    rwa [← rep_mem_prim,rep_res (mem_prim.mp hb).1]
  · exact fun _ hb => rep_mem_prim.mpr hb
  · exact fun _ hb => rep_res (mem_prim.mp hb).1
  · exact fun b _ => res_rep b
  · exact fun _ _ => rfl

theorem box_sum {m : ℕ} [NeZero m] (f : H m → ℝ) :
    ∑ b ∈ box m, f (res m b) = ∑ b : H m, f b := by
  apply sum_bij' (fun b _ => res m b) (fun b _ => rep b)
  · exact fun _ _ => mem_univ _
  · exact fun b _ => rep_mem_box b
  · exact fun _ hb => rep_res hb
  · exact fun b _ => res_rep b
  · exact fun _ _ => rfl

theorem card_H (m : ℕ) [NeZero m] : Fintype.card (H m) = m^2 := by
  rw [Fintype.card_prod, ZMod.card, sq]

theorem card_L (m : ℕ) [NeZero m] : (L m).card = B m := by
  have h := (prim_sum (m := m) (fun _ => 1)).symm
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  unfold B
  exact_mod_cast h

theorem B_pos {m : ℕ} (hm : 0 < m) : 0 < B m := by
  apply card_pos.mpr
  by_cases h : m = 1
  · exact ⟨(0,0),by simp [mem_prim, mem_box, content,h]⟩
  · have hx : 1 < m := by omega
    exact ⟨(1,0),by simp [mem_prim, mem_box, content,hx,hm]⟩

theorem angleN_theta (m : ℕ) [NeZero m] (a c : ℕ) (b : ℕ × ℕ) :
    Period (angleN m a c b) (theta (res m b) (res m (a,c))) := by
  simpa only [theta, res, dot, angleN, Nat.cast_add, Nat.cast_mul] using
    arg_nat m (a*b.1+c*b.2)

theorem theta_add (b a c : H m) :
    Period (theta b a + theta b c) (theta b (a+c)) := by
  unfold theta
  rw [show dot b (a+c) = dot b a + dot b c by simp only [dot, Prod.fst_add, Prod.snd_add]; ring]
  exact arg_add _ _

theorem theta_neg (b a : H m) : Period (-theta b a) (theta b (-a)) := by
  unfold theta
  rw [show dot b (-a) = -(dot b a) by simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring]
  exact arg_neg _

theorem theta_sub (b a c : H m) :
    Period (theta b a - theta b c) (theta b (a-c)) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ((Period.refl _).add (theta_neg _ _)).trans (theta_add _ _ _)

theorem theta_neg_left (b a : H m) : Period (-theta b a) (theta (-b) a) := by
  rw [show theta (-b) a = theta b (-a) by simp [theta, dot]]
  exact theta_neg _ _

end LatinPhase
end
