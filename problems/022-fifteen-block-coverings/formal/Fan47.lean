import Triple47
import Weights47

open Finset
namespace Stars15.Wide

variable (z : Wide)

/-- With all three contacts at q, each other quint pays only q and the
four-sets. The coefficient counts all the meetings beyond the first. -/
private theorem fan_leaf (h : Core47 z) (q : Edge) (hq : q ∈ z.G)
    (clean : ordered (z.G.erase q) = 0) (p : Edge) (hp : p ∈ z.G.erase q) :
    4*z.w p + (extra p q:ℝ)*z.w q + z.tipCost p = 153/4-z.delta := by
  have none (r : Edge) (hr : r ∈ z.G.erase q) : extra p r = 0 := by
    have a : extra p r ≤ ∑ a ∈ z.G.erase q, extra p a :=
      single_le_sum (fun _ _ => Nat.zero_le _) hr
    have b : (∑ a ∈ z.G.erase q, extra p a) ≤ ordered (z.G.erase q) :=
      single_le_sum (f := fun a => ∑ b ∈ z.G.erase q, extra a b) (fun _ _ => Nat.zero_le _) hp
    omega
  have row := (z.tip47 h p (mem_of_mem_erase hp)).1
  have zero : (∑ r ∈ z.G.erase q, (extra p r:ℝ)*z.w r) = 0 :=
    sum_eq_zero fun r hr => by simp [none r hr]
  rwa [← sum_erase_add z.G (fun r => (extra p r:ℝ)*z.w r) hq, zero, zero_add] at row

/-- If two or three contacts at q go to p, subtract two copies of p
and charge the one remaining contact at the universal quint cap. -/
private theorem fan_pair (h : Core47 z) (q : Edge) (hq : q ∈ z.G)
    (center : ∑ r ∈ z.G, extra q r = 3) (p : Edge) (hp : p ∈ z.G)
    (two : 2 ≤ extra p q) :
    153/4-z.delta ≤ 4*z.w q + 2*z.w p + 153/16 + z.tipCost q := by
  have term (r : Edge) (hr : r ∈ z.G) :
      (extra q r:ℝ)*z.w r ≤ (extra q r:ℝ)*(153/16) +
        if p = r then 2*z.w p - 2*(153/16) else 0 := by
    have cap : z.w r ≤ 153/16 := by
      linarith only [z.five_cap47 h.cap r hr (h.quints r hr),z.delta_nonneg]
    by_cases e : p = r
    · subst r
      rw [ite_eq_left rfl]
      have a : (2:ℝ) ≤ extra q p := by
        have eq : extra q p = extra p q := by simp [extra,eq_comm,inter_comm]
        rw [eq]
        exact_mod_cast two
      linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr cap)]
    · rw [ite_eq_right e,add_zero]
      exact mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)
  have total := sum_le_sum term
  rw [sum_add_distrib,← sum_mul,← Nat.cast_sum,center,sum_ite_eq,ite_eq_left hp] at total
  norm_num at total
  linarith only [total,(z.tip47 h q hq).1]

/-- The four leaf equations fix their total cost against four-sets.
Every leaf would then weigh too much to supply that cost in three tips. -/
theorem no_fan47 (h : Core47 z) (six : ordered z.G = 6)
    (q : Edge) (hq : q ∈ z.G) (center : ∑ p ∈ z.G, extra q p = 3) : False := by
  have rev : (∑ p ∈ z.G, extra p q) = 3 := by
    refine Eq.trans (sum_congr rfl (g := fun p => extra q p) ?_) center
    intro p _
    simp [extra,eq_comm,inter_comm]
  have clean : ordered (z.G.erase q) = 0 := by
    have eq := ordered_erase47 z.G q hq
    omega
  have off : (∑ p ∈ z.G.erase q, extra p q) = 3 := by
    rw [← sum_erase_add z.G (fun p => extra p q) hq,show extra q q = 0 by simp [extra],
        add_zero] at rev
    exact rev
  let L := ∑ p ∈ z.G.erase q, z.tipCost p
  have sumL : L = 6 + 12*z.delta + z.w q := by
    have eq := sum_congr rfl (z.fan_leaf h q hq clean)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,← Nat.cast_sum,off,
        sum_const,nsmul_eq_mul,card_erase_of_mem hq,h.five] at eq
    norm_num at eq
    have mass : (∑ p ∈ z.G.erase q, z.w p) + z.w q = z.H := sum_erase_add _ _ hq
    unfold L
    linarith only [eq,mass,h.mass]
  obtain ⟨count,_,total⟩ := z.extras47 h
  have cap : z.w q + z.tipCost q ≤ 81/16 - 37/4*z.delta := by
    rw [← sum_erase_add z.G z.tipCost hq] at total
    change L + z.tipCost q ≤ _ at total
    linarith only [total,sumL]
  have large (p : Edge) (hp : p ∈ z.G.erase q) :
      37/4-z.w q-13*z.delta ≤ z.w p := by
    rcases (show extra p q ≤ 1 ∨ 2 ≤ extra p q by omega) with a|a
    · have low : (extra p q:ℝ) ≤ 1 := by exact_mod_cast a
      have pay : z.tipCost p ≤ L :=
        single_le_sum (f := z.tipCost) (fun r hr => (z.tip47 h r (mem_of_mem_erase hr)).2.1) hp
      linarith only [sumL,pay,h.weight q hq,z.delta_nonneg,z.fan_leaf h q hq clean p hp,
        mul_le_of_le_one_left (z.hw q (z.high_in hq)) low]
    · linarith only [z.fan_pair h q hq center p (mem_of_mem_erase hp) a,
        cap,(z.tip47 h q hq).2.1,z.delta_nonneg]
  have leaf (p : Edge) (hp : p ∈ z.G.erase q) :
      z.tipCost p ≤ (z.tipCount p:ℝ)*((L-1/4)/3) :=
    (z.tip47 h p (mem_of_mem_erase hp)).2.2.trans
      (mul_le_mul_of_nonneg_left (by linarith only [sumL,large p hp]) (Nat.cast_nonneg _))
  have demand := sum_le_sum leaf
  rw [← sum_mul,← Nat.cast_sum] at demand
  have allowed : ((∑ p ∈ z.G.erase q, z.tipCount p : ℕ):ℝ) ≤ 3 := by
    exact_mod_cast (sum_le_sum_of_subset (f := z.tipCount) (erase_subset q z.G)).trans count
  have pos : 0 ≤ (L-1/4)/3 := by linarith only [sumL,z.hw q (z.high_in hq),z.delta_nonneg]
  have fail := demand.trans (mul_le_mul_of_nonneg_right allowed pos)
  change L ≤ 3*((L-1/4)/3) at fail
  linarith only [fail]

end Stars15.Wide
