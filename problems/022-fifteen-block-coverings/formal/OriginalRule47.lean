import OriginalDummy47

open Finset
namespace Stars15.Envelope
namespace Original

variable {s F : Family} {w : Edge → ℝ} (h : Original s F w)
include h

theorem all_active {p : Edge} (hp : p ∈ fours s) : p ⊆ active F :=
  h.full hp (by rw [h.no_short]; simp)

/-- At most 19/2 weight of three-active patterns can go through a given
active site. If there are any, they all have the same active triple. -/
theorem light {x : Site} (hx : x ∈ active F) :
    load (triples s F) w x ≤ 19/2 := by
  by_cases none : star (triples s F) x = ∅
  · rw [load,none,sum_empty]; norm_num
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr none
  obtain ⟨pt,xp⟩ := mem_filter.mp hp
  have sub : star (triples s F) x ⊆ classOf s F p := by
    intro q hq
    obtain ⟨qt,xq⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨qt,(h.parts qt pt).resolve_right ?_⟩
    intro dis
    exact disjoint_left.mp dis (mem_inter.mpr ⟨hx,xq⟩) (mem_inter.mpr ⟨hx,xp⟩)
  have le : load (triples s F) w x ≤ ∑ q ∈ classOf s F p, w q :=
    sum_le_sum_of_subset_of_nonneg sub (fun q hq _ =>
      (h.pos q (mem_filter.mp (mem_filter.mp hq).1).1).le)
  have upper := h.charge pt
  rw [h.no_short, sum_empty] at upper
  linarith [h.four_mass]

/-- A missing pair lets us erase one of the two sites and still meet the
whole triple family. The three remaining loads cannot then cover its mass. -/
theorem recover_four {p : Edge} (hp : p ∈ fours s) : p ∈ F := by
  obtain ⟨ps,pc⟩ := mem_filter.mp hp
  have old := h.all_active hp
  apply h.rows.recover h.deg_le pc (fun r hr => h.hi p ps r (h.sub hr))
  intro x xp y yp yx
  by_contra! missing
  have cover (q : Edge) (hq : q ∈ triples s F) : (p.erase x ∩ q).Nonempty := by
    obtain ⟨qs,qc⟩ := mem_filter.mp hq
    by_cases xq : x ∈ q
    · have yq : y ∈ q := by
        by_contra no
        have out : y ∉ active F ∩ q := fun hy => no (mem_inter.mp hy).2
        have pair := (h.rows.outside (h.cut qs) out).2
          ((h.rows.three h.deg_le (old yp)).trans qc.symm) x (mem_inter.mpr ⟨old xp,xq⟩)
        have same : star (star F y) x = star (star F x) y := by
          ext r
          simp only [star,mem_filter]
          tauto
        unfold freq deg at pair
        rw [same] at pair
        exact missing.ne pair
      exact ⟨y,mem_inter.mpr ⟨mem_erase.mpr ⟨yx,yp⟩,yq⟩⟩
    obtain ⟨z,hz⟩ := h.hi p ps q qs
    obtain ⟨zp,zq⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨fun e => xq (e ▸ zq),zp⟩,zq⟩⟩
  have lo (q : Edge) (hq : q ∈ triples s F) :
      w q ≤ ((p.erase x ∩ q).card : ℝ) * w q :=
    le_mul_of_one_le_left (h.pos q (mem_filter.mp hq).1).le
      (by exact_mod_cast (show 1 ≤ (p.erase x ∩ q).card from card_pos.mpr (cover q hq)))
  have lower := sum_le_sum lo
  rw [Inverse.load_sum] at lower
  have upper := sum_le_sum (s := p.erase x)
    (fun i hi => h.light (old (mem_erase.mp hi).2))
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem xp,pc] at upper
  norm_num at upper
  linarith [h.many]

end Original

/-- All four-sets in the original family belong to the chosen nine. -/
theorem original_rule : OriginalRule := by
  intro s w hi pos cap mass linear
  obtain ⟨F,sub,nine,four,meet⟩ := linear
  have h : Original s F w := ⟨hi,pos,cap,mass,sub,⟨nine,four,meet⟩⟩
  have included : Original.fours s ⊆ F := fun _ hp => h.recover_four hp
  exact (card_le_card included).trans nine.le

end Stars15.Envelope
