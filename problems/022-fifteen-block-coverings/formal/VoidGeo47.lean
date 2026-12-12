import Multiple47
import More47
import Fan47

open Finset
namespace Stars15.Wide
variable (z : Wide)

/-- The quint s has no singleton site. x, y and u name the three triple
sites. The incidence masks distinguish the four other quints. -/
structure VoidMasks47 (z : Wide) (s a b c d : Edge) (x y u : Site) : Prop where
  rows : z.G = {s,a,b,c,d}
  sa : s ≠ a
  sb : s ≠ b
  sc : s ≠ c
  sd : s ≠ d
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  xy : x ≠ y
  xu : x ≠ u
  yu : y ≠ u
  degree : (∑ p ∈ z.G, extra s p) = 2
  doubles : univ.filter (fun v => deg z.G v = 2) ⊆ s
  triples : univ.filter (fun v => deg z.G v = 3) = {x,y,u}
  maskX : star z.G x = {s,a,b}
  maskY : star z.G y = {a,c,d}
  maskU : star z.G u = {b,c,d}

/-- On s the degree sum is 10 plus the number of triples. Read by
intersections it is also 9 plus the repeated meetings at s. -/
theorem void_degree47 (h : Core47 z) (s : Edge) (hs : s ∈ z.G)
    (none : ∀ x ∈ s, deg z.G x ≠ 1) :
    (∑ p ∈ z.G, extra s p) = 2 ∧
    univ.filter (fun x => deg z.G x = 2) ⊆ s ∧
    (s.filter (fun x => deg z.G x = 3)).card = 1 := by
  obtain ⟨cnt,ord⟩ := z.count_sites47 h
  have tc := z.many_triples47 h
  have ta := z.few_triples47 h
  have six : ordered z.G = 6 := by omega
  have rev : (∑ q ∈ z.G, extra q s) = ∑ q ∈ z.G, extra s q := by
    apply sum_congr rfl
    intro q _
    simp [extra,eq_comm,inter_comm]
  have hi : (∑ q ∈ z.G, extra s q) ≤ 2 := by
    have er := ordered_erase47 z.G s hs
    have ne := z.no_fan47 h six s hs
    by_contra! bad
    apply ne
    omega
  have row (q : Edge) (hq : q ∈ z.G) :
      (s ∩ q).card = 1 + (if s = q then 4 else 0) + extra s q := by
    by_cases same : s = q
    · subst q; simp [extra,h.quints s hs]
    have meet := card_pos.mpr (z.hi s (z.high_in hs) q (z.high_in hq))
    rw [extra,ite_eq_right same,ite_eq_right same]
    omega
  have hits : (∑ x ∈ s, deg z.G x) = 9 + ∑ q ∈ z.G, extra s q := by
    rw [← Inverse.incidences_one,sum_congr rfl row]
    simp [sum_add_distrib,h.five,hs]
  have d (x : Site) (hx : x ∈ s) :
      deg z.G x = 2 + (if deg z.G x = 3 then 1 else 0) := by
    obtain ⟨lo,up⟩ := z.sites47 h x
    have ne := none x hx
    split <;> omega
  have per := sum_congr (s₂ := s) rfl d
  rw [hits,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,h.quints s hs] at per
  have split := z.site_sum47 h s
  rw [hits,h.quints s hs] at split
  have sub : s.filter (fun v => deg z.G v = 2) ⊆ univ.filter (fun v => deg z.G v = 2) :=
    filter_subset_filter _ (subset_univ _)
  have l := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨by omega,eq ▸ filter_subset _ _,by omega⟩

/-- Two distinct quints away from s can meet only at a triple site.
Indeed a double would have to contain s as well. -/
theorem void_inter47 (h : Core47 z) (s : Edge) (hs : s ∈ z.G)
    (doubles : univ.filter (fun x => deg z.G x = 2) ⊆ s)
    (a b : Edge) (ha : a ∈ z.G.erase s) (hb : b ∈ z.G.erase s) (ne : a ≠ b) :
    a ∩ b ⊆ univ.filter (fun x => deg z.G x = 3) := by
  intro x hx
  obtain ⟨xa,xb⟩ := mem_inter.mp hx
  obtain ⟨a0,ag⟩ := mem_erase.mp ha
  obtain ⟨b0,bg⟩ := mem_erase.mp hb
  have ma : a ∈ star z.G x := mem_filter.mpr ⟨ag,xa⟩
  have mb : b ∈ star z.G x := mem_filter.mpr ⟨bg,xb⟩
  have pair : ({a,b}:Family) ⊆ star z.G x := by simp [insert_subset_iff,ma,mb]
  have lo : 2 ≤ deg z.G x := by simpa [ne,deg] using card_le_card pair
  have hi := (z.sites47 h x).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra bad
  have xs := doubles (mem_filter.mpr ⟨mem_univ x,by omega⟩)
  have ms : s ∈ star z.G x := mem_filter.mpr ⟨hs,xs⟩
  have all : ({a,b,s}:Family) ⊆ star z.G x := by simp [insert_subset_iff,ma,mb,ms]
  have lt : 3 ≤ deg z.G x := by simpa [ne,a0,b0,deg] using card_le_card all
  omega

/-- Each triple off s misses just one of the four remaining quints. -/
private theorem omitted_quint (h : Core47 z) (s : Edge) (hs : s ∈ z.G)
    (y : Site) (dy : deg z.G y = 3) (ys : y ∉ s) :
    ∃ b ∈ z.G.erase s, y ∉ b ∧ ∀ p ∈ z.G.erase s, p ≠ b → y ∈ p := by
  have sub : star z.G y ⊆ z.G.erase s := by
    intro p hp
    obtain ⟨pg,yp⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨fun e => ys (e ▸ yp),pg⟩
  have num : (z.G.erase s \ star z.G y).card = 1 := by
    rw [card_sdiff_of_subset sub,card_erase_of_mem hs,h.five,show (star z.G y).card = 3 from dy]
  obtain ⟨b,eq⟩ := card_eq_one.mp num
  have mem : b ∈ z.G.erase s \ star z.G y := by rw [eq]; simp
  obtain ⟨br,bn⟩ := mem_sdiff.mp mem
  refine ⟨b,br,fun yb => bn (mem_filter.mpr ⟨mem_of_mem_erase br,yb⟩),?_⟩
  intro p hp ne
  by_contra miss
  have bad : p ∈ z.G.erase s \ star z.G y := mem_sdiff.mpr ⟨hp,fun py => miss (mem_filter.mp py).2⟩
  rw [eq,mem_singleton] at bad
  exact ne bad

private theorem mask_eq (x : Site) (dx : deg z.G x = 3)
    (a b c : Edge) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ∈ z.G) (hb : b ∈ z.G) (hc : c ∈ z.G)
    (xa : x ∈ a) (xb : x ∈ b) (xc : x ∈ c) : star z.G x = {a,b,c} := by
  have sub : ({a,b,c}:Family) ⊆ star z.G x := by
    simp [insert_subset_iff,star,ha,hb,hc,xa,xb,xc]
  exact (eq_of_subset_of_card_le sub (by rw [show (star z.G x).card = 3 from dx]; simp [ab,ac,bc])).symm

/-- The two triples outside s omit different rows. The two omitted
rows meet at its unique triple. This fixes all three masks. -/
theorem void_masks47 (h : Core47 z) (s : Edge) (hs : s ∈ z.G)
    (none : ∀ x ∈ s, deg z.G x ≠ 1) :
    ∃ a b c d : Edge, ∃ x y u : Site, VoidMasks47 z s a b c d x y u := by
  classical
  obtain ⟨r,ds,one⟩ := z.void_degree47 h s hs none
  obtain ⟨x,eq⟩ := card_eq_one.mp one
  have mem : x ∈ s.filter (fun x => deg z.G x = 3) := by rw [eq]; simp
  obtain ⟨xs,dx⟩ := mem_filter.mp mem
  let T : Edge := univ.filter (fun v => deg z.G v = 3)
  have mx : x ∈ T := mem_filter.mpr ⟨mem_univ _,dx⟩
  have tc : T.card = 3 := le_antisymm (z.few_triples47 h) (z.many_triples47 h)
  obtain ⟨y,u,yu,rest⟩ := card_eq_two.mp (show (T.erase x).card = 2 by rw [card_erase_of_mem mx,tc])
  have my : y ∈ T.erase x := by rw [rest]; simp
  have mu : u ∈ T.erase x := by rw [rest]; simp
  have yx := (mem_erase.mp my).1
  have ux := (mem_erase.mp mu).1
  have dy := (mem_filter.mp (mem_erase.mp my).2).2
  have du := (mem_filter.mp (mem_erase.mp mu).2).2
  have off (v) (hv : v ∈ T.erase x) : v ∉ s := by
    intro vs
    have bad : v ∈ s.filter (fun x => deg z.G x = 3) :=
      mem_filter.mpr ⟨vs,(mem_filter.mp (mem_erase.mp hv).2).2⟩
    rw [eq,mem_singleton] at bad
    exact (mem_erase.mp hv).1 bad
  have triples : T = {x,y,u} := by rw [← rest,insert_erase mx]
  obtain ⟨a,ha,ua,fromU⟩ := z.omitted_quint h s hs u du (off u mu)
  obtain ⟨b,hb,yb,fromY⟩ := z.omitted_quint h s hs y dy (off y my)
  have hit (p) (hp : p ∈ z.G.erase s) (q) (hq : q ∈ z.G.erase s) (ne : p ≠ q) :
      (x ∈ p ∧ x ∈ q) ∨ (y ∈ p ∧ y ∈ q) ∨ (u ∈ p ∧ u ∈ q) := by
    obtain ⟨v,hv⟩ := z.hi p (z.high_in (mem_of_mem_erase hp)) q (z.high_in (mem_of_mem_erase hq))
    have vt : v ∈ T := z.void_inter47 h s hs ds p q hp hq ne hv
    rw [triples,mem_insert,mem_insert,mem_singleton] at vt
    rcases vt with rfl|rfl|rfl <;> simp [(mem_inter.mp hv).1,(mem_inter.mp hv).2]
  have ab : a ≠ b := by
    intro same
    subst b
    have sub : z.G.erase s ⊆ star z.G x := by
      intro p hp
      have xp : x ∈ p := by
        by_cases e : p = a
        · subst p
          obtain ⟨q,hq⟩ := card_pos.mp
            (show 0 < ((z.G.erase s).erase a).card by
              rw [card_erase_of_mem ha,card_erase_of_mem hs,h.five]; decide)
          rcases hit q (mem_of_mem_erase hq) a ha (mem_erase.mp hq).1 with xy|yy|uu
          · exact xy.2
          · exact (yb yy.2).elim
          · exact (ua uu.2).elim
        exact ((hit p hp a ha e).resolve_right (by tauto)).1
      exact mem_filter.mpr ⟨mem_of_mem_erase hp,xp⟩
    have num := card_le_card sub
    rw [card_erase_of_mem hs,h.five,show (star z.G x).card = 3 from dx] at num
    omega
  have together : x ∈ a ∧ x ∈ b := (hit a ha b hb ab).resolve_right (by tauto)
  have br : b ∈ (z.G.erase s).erase a := mem_erase.mpr ⟨ab.symm,hb⟩
  obtain ⟨c,d,cd,pair⟩ := card_eq_two.mp
    (show (((z.G.erase s).erase a).erase b).card = 2 by
      rw [card_erase_of_mem br,card_erase_of_mem ha,card_erase_of_mem hs,h.five])
  have mc : c ∈ ((z.G.erase s).erase a).erase b := by rw [pair]; simp
  have md : d ∈ ((z.G.erase s).erase a).erase b := by rw [pair]; simp
  obtain ⟨cb,mc'⟩ := mem_erase.mp mc
  obtain ⟨db,md'⟩ := mem_erase.mp md
  obtain ⟨ca,hc⟩ := mem_erase.mp mc'
  obtain ⟨da,hd⟩ := mem_erase.mp md'
  obtain ⟨as',ag⟩ := mem_erase.mp ha
  obtain ⟨bs,bg⟩ := mem_erase.mp hb
  obtain ⟨cs,cg⟩ := mem_erase.mp hc
  obtain ⟨ds',dg⟩ := mem_erase.mp hd
  have rows : z.G = {s,a,b,c,d} := by rw [← pair,insert_erase br,insert_erase ha,insert_erase hs]
  exact ⟨a,b,c,d,x,y,u,rows,as'.symm,bs.symm,cs.symm,ds'.symm,ab,ca.symm,da.symm,
    cb.symm,db.symm,cd,yx.symm,ux.symm,yu,r,ds,triples,
    z.mask_eq x dx s a b as'.symm bs.symm ab hs ag bg xs together.1 together.2,
    z.mask_eq y dy a c d ca.symm da.symm cd ag cg dg (fromY a ha ab) (fromY c hc cb) (fromY d hd db),
    z.mask_eq u du b c d cb.symm db.symm cd bg cg dg (fromU b hb ab.symm) (fromU c hc ca) (fromU d hd da)⟩

end Stars15.Wide
