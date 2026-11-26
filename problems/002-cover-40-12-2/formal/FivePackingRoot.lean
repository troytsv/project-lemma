import FivePackingTree

namespace CoverForty.FivePacking
open Finset SmallCore Incidence PackingSearch

def firstPool : List ℕ := [1172,1176,1186,1188,1192,1218,1220,1224,1298,1300,1304,1314,1316,1320,1346,1348,1352,1554,1556,1560,1570,1572,1576,1602,1604,1608,2194,2196,2200,2210,2212,2216,2242,2244,2248,2322,2324,2328,2338,2370,2578,2580,2584,2594,2626,4242,4244,4248,4258,4260,4264,4290,4292,4296,4370,4372,4376,4386,4418,4626,4628,4632,4642,4674,8199,8203,8213,8217,8227,8241,8259,8273,8325,8329,8353,8385,8451,8465,8577,8707,8721,8833,9221,9225,9249,9281,9473,9729,10243,10257,10369,11265,12291,12305,12417,13313,16391,16395,16405,16409,16419,16433,16451,16465,16517,16521,16545,16577,16643,16657,16769,16899,16913,17025,17413,17417,17441,17473,17665,17921,18435,18449,18561,19457,20483,20497,20609,21505,24579,24593,24705,25601]

private def initialFilter : Finset Mask := (univ.powersetCard 4).filter fun T =>
  (∀ j, (core j ∩ T).Nonempty) ∧ ∑ j, rowExcess (core j) T ≤ 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_pool : initialFilter = support firstPool := by decide +kernel

theorem start_complete : pool ⊆ support firstPool := by
  rw [← checked_pool]
  intro T ht
  obtain ⟨size,_,hit,budget⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨size,fun j => hit (core j) (by
    apply Multiset.mem_toFinset.mpr
    exact Multiset.mem_map.mpr ⟨(j,false),by simp,rfl⟩),?_⟩
  unfold prefixCharge base at budget
  rw [Multiset.map_map] at budget
  change (∑ p : Fin 5 × Bool, rowExcess T (core p.1)) ≤ 5 at budget
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib] at budget
  have comm (j : Fin 5) : rowExcess T (core j) = rowExcess (core j) T := by
    simp [rowExcess,inter_comm]
  simp_rw [comm] at budget
  omega

theorem start_state {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin 5 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core j = T) : State [] firstPool := by
  obtain ⟨F,ok,_,sub,bound⟩ := physical_possible full cov slots realizes all
  simp only [empty_union] at sub
  exact ⟨F,ok,by simp [support],fun _ hx => mem_union_right _ (start_complete (sub hx)),bound⟩

#print axioms start_state
end CoverForty.FivePacking
