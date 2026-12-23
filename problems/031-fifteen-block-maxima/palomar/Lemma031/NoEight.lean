module

public import Lemma031.MassEight

@[expose] public section

open Finset
namespace Stars15.Envelope.Selection
open Original
variable {s F : Family} {w : Edge → ℝ} {k : ℝ} (h : Selection s F w k)
include h

/-- If two labels on a four never meet, one can be removed without
    losing any triple. Three light labels cannot cover all the triples. -/
theorem pairs {p : Edge} (hp : p ∈ fours s) {x y : Site}
    (xp : x ∈ p) (yp : y ∈ p) (yx : y ≠ x) : 1 ≤ freq (close F) x y := by
  obtain ⟨ps,pc⟩ := mem_filter.mp hp
  have old := h.full hp
  by_contra! missing
  have cover (q : Edge) (hq : q ∈ triples s F) : (p.erase x ∩ q).Nonempty := by
    obtain ⟨qs,qc⟩ := mem_filter.mp hq
    by_cases xq : x ∈ q
    · have yq : y ∈ q := by
        by_contra no
        have out : y ∉ active F ∩ q := fun hy => no (mem_inter.mp hy).2
        have ya : y ∈ active (close F) := by rw [h.frame.2.2.1]; exact old yp
        have pair := (h.frame.1.outside (h.hits hq) out).2
          ((h.frame.1.three h.frame.2.1 ya).trans qc.symm) x (mem_inter.mpr ⟨old xp,xq⟩)
        have same : star (star (close F) y) x = star (star (close F) x) y := by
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
    le_mul_of_one_le_left (h.pos q (mem_filter.mp hq).1)
      (by exact_mod_cast (show 1 ≤ (p.erase x ∩ q).card from card_pos.mpr (cover q hq)))
  have lower := sum_le_sum lo
  rw [Inverse.load_sum] at lower
  have n : (p.erase x).card = 3 := by rw [card_erase_of_mem xp,pc]
  have ne := card_pos.mp (show 0 < (p.erase x).card by omega)
  have upper := sum_lt_sum_of_nonempty ne
    (fun i hi => h.light (old (mem_erase.mp hi).2))
  rw [sum_const,nsmul_eq_mul,n,←mul_sum] at upper
  norm_num at upper
  linarith

/-- Only the eight real rows are required to meet p.
    A missing four forces all eight intersections to be double. -/
theorem recover {p : Edge} (hp : p ∈ fours s) : p ∈ close F := by
  obtain ⟨ps,pc⟩ := mem_filter.mp hp
  let G := close F
  let m := fun r : Edge => (p ∩ r).card
  have sub : F ⊆ G := subset_insert _ _
  have lo (r : Edge) (hr : r ∈ F) : 1 ≤ m r := card_pos.mpr (h.hi p ps r (h.sub hr))
  have size (x : Site) (hx : x ∈ p) : (star G x).card = 3 := by
    have xa : x ∈ active (close F) := by rw [h.frame.2.2.1]; exact h.full hp hx
    exact h.frame.1.three h.frame.2.1 xa
  have total : (∑ r ∈ G, m r) = 12 := by
    unfold m
    rw [Inverse.incidences_one, sum_congr rfl
       (show ∀ x ∈ p, deg G x = 3 from size), sum_const,smul_eq_mul,pc]
  have six (x : Site) (hx : x ∈ p) : 6 ≤ ∑ r ∈ star G x, m r := by
    unfold m
    rw [star_incidence,← add_sum_erase p _ hx,freq_self_row]
    have d : deg G x = 3 := size x hx
    have lower := sum_le_sum (s := p.erase x)
      (fun y hy => h.pairs hp hx (mem_erase.mp hy).2 (mem_erase.mp hy).1)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,pc] at lower
    rw [d]
    change _ ≤ _ + ∑ y ∈ p.erase x, freq (close F) x y
    omega
  by_contra absent
  have upper (r : Edge) (hr : r ∈ G) : m r ≤ 2 := by
    have miss : ¬ p ⊆ r := fun pr =>
      absent ((eq_of_subset_of_card_le pr (by rw [pc,h.frame.1.four r hr])).symm ▸ hr)
    obtain ⟨x,hx⟩ := sdiff_nonempty.mpr miss
    obtain ⟨xp,xr⟩ := mem_sdiff.mp hx
    let U := insert r (star G x)
    have fresh : r ∉ star G x := fun hs => xr (mem_filter.mp hs).2
    have inc : U ⊆ G := insert_subset hr (filter_subset _ _)
    have cardU : U.card = 4 := by rw [show U = insert r (star G x) from rfl,
      card_insert_of_notMem fresh,size x xp]
    have many : 4 ≤ (F \ U).card := by
      rw [card_sdiff]
      have lim : (U ∩ F).card ≤ U.card := card_le_card inter_subset_left
      have lim' : (F ∩ U).card ≤ U.card := card_le_card inter_subset_right
      have := h.eight
      omega
    have lows := sum_le_sum (s := F \ U) (fun a ha => lo a (mem_sdiff.mp ha).1)
    rw [sum_const,smul_eq_mul] at lows
    have le : (∑ a ∈ F \ U, m a) ≤ ∑ a ∈ G \ U, m a :=
      sum_le_sum_of_subset (sdiff_subset_sdiff sub (Subset.refl _))
    have splitSum : (∑ a ∈ G \ U, m a) + (∑ a ∈ U, m a) = 12 := (sum_sdiff inc).trans total
    have cost : (∑ a ∈ U, m a) = m r + ∑ a ∈ star G x, m a := sum_insert fresh
    have := six x xp
    omega
  have two (r : Edge) (hr : r ∈ F) : m r = 2 := by
    obtain ⟨x,hx⟩ := h.hi p ps r (h.sub hr)
    obtain ⟨xp,xr⟩ := mem_inter.mp hx
    have bnd (q : Edge) (hq : q ∈ star G x) : m q ≤ 2 := upper q (mem_filter.mp hq).1
    have eq := (sum_eq_sum_iff_of_le bnd).mp
      (le_antisymm (sum_le_sum bnd) (by rw [sum_const,smul_eq_mul,size x xp]; exact six x xp))
    exact eq r (mem_filter.mpr ⟨sub hr,xr⟩)
  have contradiction : (∑ r ∈ F, m r) ≤ ∑ r ∈ G, m r := sum_le_sum_of_subset sub
  rw [sum_congr rfl two,sum_const,smul_eq_mul,h.eight,total] at contradiction
  omega

theorem incompatible (ten : 10 ≤ (fours s).card) : False := by
  have sub : fours s ⊆ close F := fun _ hp => h.recover hp
  have lim := card_le_card sub
  rw [h.frame.1.nine] at lim
  omega

end Stars15.Envelope.Selection
