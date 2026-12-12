import VoidGeo47

open Finset
namespace Stars15.Wide
variable (z : Wide) {s a b c d : Edge} {x y u : Site}

/-- The two meetings of c and d consume the whole off-s repeat budget. -/
theorem void_pairs47 (h : Core47 z) (v : VoidMasks47 z s a b c d x y u) :
    extra a b = 0 ∧ extra a c = 0 ∧ extra a d = 0 ∧
    extra b c = 0 ∧ extra b d = 0 ∧ extra c d = 1 := by
  have hs : s ∈ z.G := by simp [v.rows]
  have rows : z.G.erase s = {a,b,c,d} := by
    rw [v.rows,erase_insert (by simp [v.sa,v.sb,v.sc,v.sd])]
  have sum4 (f : Edge → ℕ) : ∑ r ∈ z.G.erase s, f r = f a + (f b + (f c + f d)) := by
    rw [rows,sum_insert (by simp [v.ab,v.ac,v.ad] : a ∉ ({b,c,d}:Family)),
      sum_insert (by simp [v.bc,v.bd] : b ∉ ({c,d}:Family)),sum_pair v.cd]
  have sym (p q : Edge) : extra p q = extra q p := by simp [extra,eq_comm,inter_comm]
  have self (p : Edge) : extra p p = 0 := by simp [extra]
  have off : ordered (z.G.erase s) = 2 := by
    have rev : (∑ q ∈ z.G, extra q s) = ∑ q ∈ z.G, extra s q :=
      sum_congr rfl (fun q _ => sym q s)
    have eq := ordered_erase47 z.G s hs
    rw [rev,v.degree] at eq
    have ord := (z.count_sites47 h).2
    rw [v.triples] at ord
    simp [v.xy,v.xu,v.yu] at ord
    omega
  have yy : y ∈ c ∩ d := mem_inter.mpr
    ⟨(mem_filter.mp (show c ∈ star z.G y by simp [v.maskY])).2,
      (mem_filter.mp (show d ∈ star z.G y by simp [v.maskY])).2⟩
  have uu : u ∈ c ∩ d := mem_inter.mpr
    ⟨(mem_filter.mp (show c ∈ star z.G u by simp [v.maskU])).2,
      (mem_filter.mp (show d ∈ star z.G u by simp [v.maskU])).2⟩
  have pair : ({y,u}:Edge) ⊆ c ∩ d := by simp only [insert_subset_iff,singleton_subset_iff,yy,uu,and_self]
  have cd : 2 ≤ (c ∩ d).card := by simpa [v.yu] using card_le_card pair
  have pos : 1 ≤ extra c d := by rw [extra,ite_eq_right v.cd]; omega
  simp only [ordered,sum4,self,sym b a,sym c a,sym d a,sym c b,sym d b,sym d c] at off
  omega

/-- When p is c or d and meets s once, remove its two triple sites and
the unique point shared with s. All remaining points are singletons. -/
theorem void_single47 (h : Core47 z) (v : VoidMasks47 z s a b c d x y u)
    (p : Edge) (hp : p = c ∨ p = d) (clean : extra s p = 0) :
    ∃ i j k : Site, i ≠ j ∧ star z.G i = {p} ∧ star z.G j = {p} ∧ star z.G k = {p,s} := by
  have hs : s ∈ z.G := by simp [v.rows]
  have pg : p ∈ z.G := by rcases hp with rfl|rfl <;> simp [v.rows]
  have sp : s ≠ p := by rcases hp with rfl|rfl <;> exact (by first | exact v.sc | exact v.sd)
  have noX : x ∉ p := by
    intro xp
    have bad : p ∈ star z.G x := mem_filter.mpr ⟨pg,xp⟩
    rw [v.maskX] at bad
    rcases hp with rfl|rfl
    · simp [v.sc.symm,v.ac.symm,v.bc.symm] at bad
    · simp [v.sd.symm,v.ad.symm,v.bd.symm] at bad
  have hit := card_pos.mpr (z.hi s (z.high_in hs) p (z.high_in pg))
  rw [extra,ite_eq_right sp] at clean
  obtain ⟨k,eq⟩ := card_eq_one.mp (show (s ∩ p).card = 1 by omega)
  have mk : k ∈ s ∩ p := by simp [eq]
  obtain ⟨ks,kp⟩ := mem_inter.mp mk
  have pair : ({p,s}:Family) ⊆ star z.G k := by simp [insert_subset_iff,star,kp,ks,pg,hs]
  have low : deg z.G k ≤ 2 := by
    by_contra! big
    have high := (z.sites47 h k).2
    have t : k ∈ univ.filter (fun v => deg z.G v = 3) := mem_filter.mpr ⟨mem_univ _,by omega⟩
    rw [v.triples,mem_insert,mem_insert,mem_singleton] at t
    have sk : s ∈ star z.G k := mem_filter.mpr ⟨hs,ks⟩
    rcases t with rfl|rfl|rfl
    · exact noX kp
    · simp [v.maskY,v.sa,v.sc,v.sd] at sk
    · simp [v.maskU,v.sb,v.sc,v.sd] at sk
  have tk : star z.G k = {p,s} := (eq_of_subset_of_card_le pair
    (by simpa [deg,sp.symm] using low)).symm
  have many : 1 < (p \ {y,u,k}).card := by
    have count := card_sdiff_add_card_inter p ({y,u,k}:Edge)
    have le := card_le_card (inter_subset_right (s₁:=p) (s₂:=({y,u,k}:Edge)))
    have three : ({y,u,k}:Edge).card ≤ 3 := by
      have := card_insert_le y ({u,k}:Edge)
      have := card_insert_le u ({k}:Edge)
      simp only [card_singleton] at *
      omega
    rw [h.quints p pg] at count
    omega
  have single (t : Site) (ht : t ∈ p \ {y,u,k}) : star z.G t = {p} := by
    obtain ⟨tp,out⟩ := mem_sdiff.mp ht
    simp only [mem_insert,mem_singleton,not_or] at out
    have small : deg z.G t ≤ 1 := by
      have hi := (z.sites47 h t).2
      by_contra! big
      rcases (show deg z.G t = 2 ∨ deg z.G t = 3 by omega) with two|three
      · have ts := v.doubles (mem_filter.mpr ⟨mem_univ t,two⟩)
        have same : t ∈ s ∩ p := mem_inter.mpr ⟨ts,tp⟩
        rw [eq,mem_singleton] at same
        exact out.2.2 same
      · have mt : t ∈ univ.filter (fun v => deg z.G v = 3) := mem_filter.mpr ⟨mem_univ _,three⟩
        rw [v.triples,mem_insert,mem_insert,mem_singleton] at mt
        rcases mt with rfl|rfl|rfl
        · exact noX tp
        · exact out.1 rfl
        · exact out.2.1 rfl
    have sub : ({p}:Family) ⊆ star z.G t := singleton_subset_iff.mpr (mem_filter.mpr ⟨pg,tp⟩)
    exact (eq_of_subset_of_card_le sub (by simpa [deg] using small)).symm
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp many
  exact ⟨i,j,k,ne,single i hi,single j hj,tk⟩

end Stars15.Wide
