module

public import Lemma031.Extra

@[expose] public section

open Finset
namespace Stars15.Envelope
namespace Aff
variable {F Q : Family} {w : Edge → ℕ} (h : Aff F Q w)
include h

def used (Q F : Family) : Edge :=
  univ.filter (fun d => d ∉ active F ∧ ∃ p ∈ extra Q F, d ∈ p)

theorem pay (U : Edge) (oldU : U ⊆ active F)
    (inc : ∀ p ∈ extra Q F, ∃ A B x d, Tip F p A B x d ∧ A ∪ B ⊆ U) :
    30 * (used Q F).card + 42 ≤ U.card * 11 := by
  let M := used Q F
  have tr (p : Edge) (pt : p ∈ triples Q F) :
      3 * M.card * w p ≤ ((U ∩ p).card + 3 * (M ∩ p).card) * w p := by
    apply Nat.mul_le_mul_right
    by_cases sub : M ⊆ p
    · rw [inter_eq_left.mpr sub]; omega
    obtain ⟨d,dh⟩ := sdiff_nonempty.mpr sub
    obtain ⟨dm,dp⟩ := mem_sdiff.mp dh
    obtain ⟨_,_,q,qe,dq⟩ := mem_filter.mp dm
    obtain ⟨A,B,x,e,b,covers⟩ := inc q qe
    have de : d = e := by
      rw [b.eq] at dq
      exact (mem_insert.mp dq).resolve_right (fun m =>
        (mem_filter.mp dm).2.1 (insert_subset (h.old b.b b.xb) (h.old b.a) m))
    subst e
    have incl : active F ∩ p ⊆ U := by
      rcases h.classify qe b pt dp with eq|eq
      · rw [eq]; exact subset_union_left.trans covers
      · rw [eq]; exact subset_union_right.trans covers
    have u := card_le_card (show active F ∩ p ⊆ U ∩ p from
      subset_inter incl inter_subset_right)
    rw [(h.classOf pt).1] at u
    have cm : (M \ p).card ≤ 1 := by
      have sub' : M \ p ⊆ (univ \ active F) \ (p \ active F) := by
        intro i hi
        obtain ⟨im,ip⟩ := mem_sdiff.mp hi
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp im).2.1⟩,
          fun m => ip (mem_sdiff.mp m).1⟩
      have hh := card_le_card sub'
      rw [card_sdiff_of_subset (sdiff_subset_sdiff (subset_univ p) (Subset.refl _)),
        card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.rows.twelve h.cap] at hh
      have hp := card_sdiff_add_card_inter p (active F)
      rw [inter_comm,(h.classOf pt).1,h.five p (mem_filter.mp pt).1] at hp
      omega
    have := card_sdiff_add_card_inter M p
    omega
  have ex (p : Edge) (pe : p ∈ extra Q F) :
      7 * w p ≤ ((U ∩ p).card + 3 * (M ∩ p).card) * w p := by
    apply Nat.mul_le_mul_right
    obtain ⟨A,B,x,d,b,covers⟩ := inc p pe
    have bound : active F ∩ p ⊆ U := by
      rw [h.cut b]
      exact (insert_subset (mem_union_right A b.xb) subset_union_left).trans covers
    have c := card_le_card (subset_inter bound inter_subset_right : active F ∩ p ⊆ U ∩ p)
    rw [h.width pe] at c
    have dpos : 0 < (M ∩ p).card := card_pos.mpr ⟨d,mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,b.da,p,pe,td b⟩,td b⟩⟩
    omega
  have cost := Nat.add_le_add (sum_le_sum ex) (sum_le_sum tr)
  rw [←mul_sum,←mul_sum,h.totals.2,h.totals.1, extra,
      sum_sdiff (show triples Q F ⊆ Q from filter_subset _ _)] at cost
  simp_rw [add_mul, mul_assoc] at cost
  rw [sum_add_distrib,←mul_sum,Inverse.incidences,Inverse.incidences,
      sum_congr (s₁ := U) rfl (fun i hi => (h.loads i).trans (ite_eq_left (oldU hi))),
      sum_congr (s₁ := M) rfl (fun i hi => (h.loads i).trans (ite_eq_right (mem_filter.mp hi).2.1)),
      sum_const,sum_const,smul_eq_mul,smul_eq_mul] at cost
  change 30 * M.card + 42 ≤ U.card * 11
  omega

end Aff
end Stars15.Envelope
