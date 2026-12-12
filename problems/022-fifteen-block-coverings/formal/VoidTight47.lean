import VoidPairs47

open Finset
namespace Stars15.Wide
variable (z : Wide) {s a b c d : Edge} {x y u : Site}

private theorem void_full47 (h : Core47 z) (v : VoidMasks47 z s a b c d x y u) :
    ∀ t ∈ s, deg z.G t ≠ 1 := by
  let D := univ.filter (fun t => deg z.G t = 2)
  have xs := (mem_filter.mp (show s ∈ star z.G x by simp [v.maskX])).2
  have dx : deg z.G x = 3 := (mem_filter.mp
    (show x ∈ univ.filter (fun t => deg z.G t = 3) by simp [v.triples])).2
  have dc : D.card = 4 := by
    have count := (z.count_sites47 h).1
    rw [v.triples] at count
    simp [v.xy,v.xu,v.yu] at count
    unfold D
    omega
  have sub : insert x D ⊆ s := insert_subset_iff.mpr ⟨xs,v.doubles⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem (by simp [D,dx] : x ∉ D),dc,h.quints s (by simp [v.rows])])
  intro t ht
  rw [← eq,mem_insert] at ht
  rcases ht with rfl|mem
  · omega
  have two := (mem_filter.mp mem).2
  omega

/-- A four through a triple off s must meet s at a second nonsingle
site. At total cost two it uses the whole budget, so no four can
meet either of the other two triples. -/
private theorem void_touch47 (h : Core47 z) (hs : s ∈ z.G)
    (full : ∀ t ∈ s, deg z.G t ≠ 1)
    (few : (∑ q ∈ z.G, z.tipCount q) ≤ 2)
    (w : Site) (tr : deg z.G w = 3) (off : w ∉ s) (touched : (star z.F w).Nonempty)
    (r : Site) (dr : deg z.G r = 3) (ne : r ≠ w) :
    load z.G z.w r = 93/4 := by
  obtain ⟨p,hp⟩ := touched
  obtain ⟨pf,wp⟩ := mem_filter.mp hp
  let cost := fun p : Edge => ∑ q ∈ z.G, extra p q
  have small : (∑ p ∈ z.F, cost p) ≤ 2 := by
    unfold tipCount at few
    rw [sum_comm] at few
    refine le_trans (le_of_eq ?_) few
    exact sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => by simp [extra,eq_comm,inter_comm]))
  have budget : cost p + ∑ q ∈ z.F.erase p, cost q ≤ 2 := by
    rw [add_comm,sum_erase_add _ _ pf]
    exact small
  have hits := z.site_sum47 h p
  rw [z.size_F pf,z.four_quint_hits47 h p pf] at hits
  have pays : 1 + cost p = (p.filter (fun t => deg z.G t = 2)).card +
      2 * (p.filter (fun t => deg z.G t = 3)).card := by
    unfold cost
    omega
  have wt : w ∈ p.filter (fun t => deg z.G t = 3) := mem_filter.mpr ⟨wp,tr⟩
  have two : 2 ≤ cost p := by
    obtain ⟨k,hk⟩ := z.hi s (z.high_in hs) p (z.in_s pf)
    obtain ⟨ks,kp⟩ := mem_inter.mp hk
    have hi := (z.sites47 h k).2
    have lo := (z.sites47 h k).1
    have nonsingle := full k ks
    rcases (show deg z.G k = 2 ∨ deg z.G k = 3 by omega) with dk|dk
    · have md := card_pos.mpr (show (p.filter (fun t => deg z.G t = 2)).Nonempty from
        ⟨k,mem_filter.mpr ⟨kp,dk⟩⟩)
      have mt := card_pos.mpr (show (p.filter (fun t => deg z.G t = 3)).Nonempty from ⟨w,wt⟩)
      omega
    · have wk : w ≠ k := by rintro rfl; contradiction
      have mt := one_lt_card.mpr (show ∃ i ∈ p.filter (fun t => deg z.G t = 3),
        ∃ j ∈ p.filter (fun t => deg z.G t = 3), i ≠ j from ⟨w,wt,k,mem_filter.mpr ⟨kp,dk⟩,wk⟩)
      omega
  have empty : star z.F r = ∅ := by
    by_contra! used
    obtain ⟨q,hq⟩ := used
    obtain ⟨qf,rq⟩ := mem_filter.mp hq
    have rt : r ∈ q.filter (fun t => deg z.G t = 3) := mem_filter.mpr ⟨rq,dr⟩
    by_cases same : q = p
    · subst q
      have mt := one_lt_card.mpr (show ∃ i ∈ p.filter (fun t => deg z.G t = 3),
        ∃ j ∈ p.filter (fun t => deg z.G t = 3), i ≠ j from ⟨r,rt,w,wt,ne⟩)
      omega
    have mt := card_pos.mpr (show (q.filter (fun t => deg z.G t = 3)).Nonempty from ⟨r,rt⟩)
    have bound := mt.trans_le ((z.triple_row47 h q qf).trans
      (single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨same,qf⟩)))
    omega
  have low : load z.F z.w r = 0 := by rw [load,empty,sum_empty]
  have parts := z.parts r
  rw [low,zero_add,h.tight,h.cap] at parts
  exact parts

theorem void_tight47 (h : Core47 z) (v : VoidMasks47 z s a b c d x y u)
    (few : (∑ q ∈ z.G, z.tipCount q) ≤ 2) :
    z.w a + z.w c + z.w d = 93/4 ∧ z.w b + z.w c + z.w d = 93/4 := by
  have hs : s ∈ z.G := by simp [v.rows]
  have full := z.void_full47 h v
  have dx : deg z.G x = 3 := by simp [deg,v.maskX,v.sa,v.sb,v.ab]
  have dy : deg z.G y = 3 := by simp [deg,v.maskY,v.ac,v.ad,v.cd]
  have du : deg z.G u = 3 := by simp [deg,v.maskU,v.bc,v.bd,v.cd]
  have ys : y ∉ s := by
    intro hit
    have bad : s ∈ star z.G y := mem_filter.mpr ⟨hs,hit⟩
    simp [v.maskY,v.sa,v.sc,v.sd] at bad
  have us : u ∉ s := by
    intro hit
    have bad : s ∈ star z.G u := mem_filter.mpr ⟨hs,hit⟩
    simp [v.maskU,v.sb,v.sc,v.sd] at bad
  have total := h.mass
  simp [H,v.rows,v.sa,v.sb,v.sc,v.sd,v.ab,v.ac,v.ad,v.bc,v.bd,v.cd] at total
  have tx : load z.G z.w x = z.w s + (z.w a + z.w b) := by
    simp [load,v.maskX,v.sa,v.sb,v.ab]
  have ty : load z.G z.w y = z.w a + (z.w c + z.w d) := by
    simp [load,v.maskY,v.ac,v.ad,v.cd]
  have tu : load z.G z.w u = z.w b + (z.w c + z.w d) := by
    simp [load,v.maskU,v.bc,v.bd,v.cd]
  have unc (t : Site) (off : star z.F t = ∅) : load z.G z.w t = 93/4 := by
    have low : load z.F z.w t = 0 := by rw [load,off,sum_empty]
    have parts := z.parts t
    rw [low,zero_add,h.tight,h.cap] at parts
    exact parts
  constructor
  · by_cases touched : (star z.F y).Nonempty
    · have other := z.void_touch47 h hs full few y dy ys touched
      have bg : b ∈ z.G := by simp [v.rows]
      exfalso
      linarith only [other x dx v.xy,other u du v.yu.symm,tx,tu,total,z.delta_nonneg,
        z.five_cap47 h.cap b bg (h.quints b bg)]
    linarith only [ty,unc y (not_nonempty_iff_eq_empty.mp touched)]
  · by_cases touched : (star z.F u).Nonempty
    · have other := z.void_touch47 h hs full few u du us touched
      have ag : a ∈ z.G := by simp [v.rows]
      exfalso
      linarith only [other x dx v.xu,other y dy v.yu,tx,ty,total,z.delta_nonneg,
        z.five_cap47 h.cap a ag (h.quints a ag)]
    linarith only [tu,unc u (not_nonempty_iff_eq_empty.mp touched)]

end Stars15.Wide
