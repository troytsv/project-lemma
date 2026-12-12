import Peak47
import Loss47
import Ordered47
import Missing47

open Finset
namespace Stars15.Wide
variable (z : Wide)

/-- The classification remaining at the exact envelope endpoint. -/
structure Core47 (z : Wide) : Prop where
  cap : z.C = 93/4
  ten : z.F.card = 10
  five : z.G.card = 5
  quints : ∀ q ∈ z.G, q.card = 5
  tight : ∀ x, load z.s z.w x = z.C
  mass : z.H = 147/4 - 4*z.delta
  delta : z.delta < 3/8
  deficit : z.D z.F = 35/4 - 5*z.delta
  weight : ∀ q ∈ z.G, 63/16 - 15/4*z.delta ≤ z.w q
  price : z.highCost z.F ≤ 15 - 20*z.delta
  degree : ∀ x, deg z.F x ≤ 5
  site : ∀ x, 39/8 ≤ load z.G z.w x

theorem core47 (cap : z.C = 93/4) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C)
    (bad : ¬Envelope.Nine z.s) : Core47 z := by
  obtain ⟨t,c,hq,tight,lo,_,cost⟩ := z.five_high47 cap bound full bad
  have maxf := z.ten_degree47 cap t c tight lo
  have site := z.high_floor47 cap tight maxf
  have large : 55/8 < z.D z.F := by
    by_contra! sm
    obtain ⟨u,v⟩ := z.low_mass47 cap tight maxf cost sm
    obtain ⟨r,s⟩ := z.orders47 cap t bad sm
    exact z.loss47 t u v r s sm
  have a := z.accounting
  norm_num [t] at a
  have b := z.balance
  have st := z.total_tight tight
  have dn := z.delta_nonneg
  have n0 : z.N.card = 0 := by
    by_contra nz
    have ranks := z.ranks_card
    obtain ⟨q,hg,ge,one,pr,_,_⟩ := z.mixed (by omega)
    have le : z.w q ≤ z.P := by
      rw [pr]
      have r : (6:ℝ) ≤ q.card := by exact_mod_cast ge
      exact le_mul_of_one_le_left (z.hw q (z.high_in hg)) (by linarith)
    have rest (p) (hp : p ∈ z.G.erase q) : p.card = 5 := by
      rcases z.q_or_n (mem_of_mem_erase hp) with h|h
      · exact z.q_size h
      rw [one,mem_singleton] at h
      exact ((mem_erase.mp hp).1 h).elim
    rcases z.missing47 cap c site q hg rest with h|h <;> linarith
  obtain ⟨pz,qs,_⟩ := z.all_quints n0
  refine ⟨cap,t,c,qs,tight,by linarith,by linarith,by linarith,?_,by linarith,maxf,site⟩
  intro q h
  rcases z.missing47 cap c site q h (fun p hp => qs p (mem_of_mem_erase hp)) with u|u <;>
    linarith

#print axioms core47
end Stars15.Wide
