import Physical15

open Finset
namespace Stars15.Model
namespace FourQ

structure Data (z : Model) (δ : ℝ) : Prop where
  t : z.F.card = 11
  h : z.G.card = 4
  hq : ∀ q ∈ z.G, q.card = 5
  tight : ∀ x, load z.s z.w x = 24
  cover : ∀ x, (star z.G x).Nonempty
  δ0 : 0 ≤ δ
  H : (∑ q ∈ z.G, z.w q) = 36 - 4*δ
  cap5 : ∀ q ∈ z.G, 4*z.w q ≤ 39-δ
  cap4 : ∀ p ∈ z.F, 3*z.w p ≤ 15-δ
  charge : ∀ p ∈ z.s, (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) +
    ((p.card:ℝ)-1)*z.w p ≤ 24*(p.card:ℝ)-81-δ
  pos : ∀ p ∈ z.s, 0 < z.w p

variable {z : Model} {δ : ℝ} (a : Data z δ)

private theorem row (A : Family) (p : Edge) :
    (∑ x ∈ p, deg A x) = ∑ q ∈ A, (p ∩ q).card := by
  calc
    _ = ∑ x ∈ p, ∑ q ∈ A, if x ∈ q then 1 else 0 := by simp [deg,star]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      simp only [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one]

private theorem large (A : Family) (x : Site) (w : Edge → ℝ) (c : ℝ)
    (hc : ∀ q ∈ A, w q ≤ c) : load A w x ≤ (deg A x : ℝ) * c := by
  rw [deg,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun q hq => hc q (mem_filter.mp hq).1

include a

private theorem totals : (∑ x, deg z.F x) = 44 ∧ (∑ x, deg z.G x) = 20 := by
  constructor
  · rw [sum_deg z.F (fun _ hp => (mem_filter.mp hp).2),a.t]
  · rw [row]
    simp only [univ_inter]
    rw [sum_congr rfl a.hq]
    simp [a.h]

private theorem triple : ∃ x, 3 ≤ deg z.G x := by
  by_contra! no
  have small (x : Site) : deg z.G x * deg z.G x + 2 ≤ 3 * deg z.G x := by
    have lo : 0 < deg z.G x := card_pos.mpr (a.cover x)
    have hi := no x
    interval_cases deg z.G x <;> decide
  have low (p) (hp : p ∈ z.G) : 8 ≤ ∑ x ∈ p, deg z.G x := by
    have atLeast (q) (hq : q ∈ z.G.erase p) : 1 ≤ (p ∩ q).card :=
      card_pos.mpr (z.hi p (mem_filter.mp hp).1 q (mem_filter.mp (mem_of_mem_erase hq)).1)
    have h := sum_le_sum atLeast
    simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hp,a.h] at h
    rw [row,← sum_erase_add z.G (fun q => (p ∩ q).card) hp,inter_self,a.hq p hp]
    omega
  have double : (∑ x, deg z.G x * deg z.G x) = ∑ p ∈ z.G, ∑ x ∈ p, deg z.G x := by
    calc
      _ = ∑ x : Site, ∑ p ∈ z.G, if x ∈ p then deg z.G x else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter,sum_const,smul_eq_mul]
        rfl
      _ = _ := by
        rw [sum_comm]
        simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  have h := sum_le_sum low
  have g := sum_le_sum (s := (univ : Edge)) (fun x _ => small x)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    a.h,(totals a).2,double] at h g
  omega

/-- A counterexample would need six savings against the degrees
6 - 2n, where n counts the quints incident at the site. -/
private theorem upper_delta : δ ≤ 3/5 := by
  by_contra! high
  have lb (x : Site) : 6 ≤ deg z.F x + 2*deg z.G x := by
    have f := large z.F x z.w (24/5) (fun p hp => by linarith [a.cap4 p hp])
    have g := large z.G x z.w ((39-δ)/4) (fun p hp => by linarith [a.cap5 p hp])
    have pos : (0:ℝ) < deg z.G x := by exact_mod_cast card_pos.mpr (a.cover x)
    have strict := mul_lt_mul_of_pos_left (show (39-δ)/4 < (48:ℝ)/5 by linarith) pos
    by_contra! fail
    have small : (deg z.F x : ℝ) + 2 * deg z.G x ≤ 5 := by
      exact_mod_cast (show deg z.F x + 2 * deg z.G x ≤ 5 by omega)
    linarith [z.parts x,a.tight x]
  have tot := sum_le_sum (s := (univ : Edge)) (fun x _ => lb x)
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,← mul_sum,
    (totals a).1,(totals a).2] at tot
  omega

private theorem missing {x : Site} (hx : 3 ≤ deg z.G x) :
    ∃ q ∈ z.G, x ∉ q ∧ (∀ p ∈ z.G, p ≠ q → x ∈ p) ∧ 5*z.w q = 48 ∧ δ = 3/5 := by
  let B := star z.G x
  have sub : B ⊆ z.G := filter_subset _ _
  have small : (z.G \ B).card ≤ 1 := by
    have hx' : 3 ≤ B.card := hx
    have := card_sdiff_add_card_eq_card sub
    have := a.h
    omega
  have f : 0 ≤ load z.F z.w x :=
    sum_nonneg fun p hp => z.hw p (mem_filter.mp (mem_filter.mp hp).1).1
  have mass : (∑ p ∈ z.G \ B, z.w p) + load z.G z.w x = 36 - 4*δ :=
    (sum_sdiff sub).trans a.H
  have positive : (z.G \ B).Nonempty := by
    by_contra fail
    rw [not_nonempty_iff_eq_empty.mp fail,sum_empty] at mass
    linarith [a.tight x,z.parts x,upper_delta a]
  obtain ⟨q,hq⟩ := positive
  obtain ⟨hg,miss⟩ := mem_sdiff.mp hq
  have eq : z.G \ B = {q} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hq)
    (by simpa using small) |>.symm
  rw [eq,sum_singleton] at mass
  refine ⟨q,hg,fun h => miss (mem_filter.mpr ⟨hg,h⟩),?_,?_,?_⟩
  · intro p hp ne
    by_contra no
    have mem : p ∈ z.G \ B := mem_sdiff.mpr ⟨hp,fun h => no (mem_filter.mp h).2⟩
    exact ne (mem_singleton.mp (eq ▸ mem))
  all_goals linarith [a.tight x,z.parts x,a.cap5 q hg,upper_delta a]


/-- At the forced endpoint an edge reaching its cap has exactly one
meeting with every other positive edge. -/
private theorem regular (p : Edge) (hp : p ∈ z.s)
    (sat : ((p.card:ℝ)-1)*z.w p = 24*(p.card:ℝ)-81-δ)
    (q : Edge) (hq : q ∈ z.s) (ne : p ≠ q) : (p ∩ q).card = 1 := by
  have low : 1 ≤ (p ∩ q).card := card_pos.mpr (z.hi p hp q hq)
  by_contra fail
  have extra1 : (1 : ℝ) ≤ extra p q := by
    exact_mod_cast (show 1 ≤ extra p q by rw [extra,ite_eq_right ne]; omega)
  have paid := single_le_sum (s := z.s) (f := fun b => (extra p b : ℝ) * z.w b)
    (fun b hb => mul_nonneg (Nat.cast_nonneg _) (z.hw b hb)) hq
  have pos := a.pos q hq
  linarith [a.charge p hp,mul_le_mul_of_nonneg_right extra1 pos.le]

private theorem sat_quint (ed : δ = 3/5) {q : Edge} (hq : q ∈ z.G)
    (heavy : 5*z.w q = 48) :
    ∀ p ∈ z.s, q ≠ p → (q ∩ p).card = 1 := by
  apply regular a q (mem_filter.mp hq).1
  rw [a.hq q hq]
  norm_num
  linarith

private theorem fg_ne {p q : Edge} (hp : p ∈ z.F) (hq : q ∈ z.G) : p ≠ q := by
  have f : p.card = 4 := (mem_filter.mp hp).2
  have g := a.hq q hq
  intro e
  rw [e] at f
  omega

private theorem four_cap (ed : δ = 3/5) (x : Site) :
    5 * load z.F z.w x ≤ 24 * deg z.F x := by
  have b := large z.F x z.w (24/5) (fun p hp => by linarith [a.cap4 p hp])
  linarith

private theorem quint_cap (ed : δ = 3/5) (x : Site) :
    5 * load z.G z.w x ≤ 48 * deg z.G x := by
  have b := large z.G x z.w (48/5) (fun q hq => by linarith [a.cap5 q hq])
  linarith

/-- A four at an intersection of two quints cannot be saturated: then
it would use exactly one site from each quint, and all four sites
already have positive high degree. -/
private theorem strict_cap (ed : δ = 3/5) (x : Site) (double : 2 ≤ deg z.G x)
    (has : 0 < deg z.F x) : 5 * load z.F z.w x < 24 * deg z.F x := by
  have lt (p) (hp : p ∈ star z.F x) : 5*z.w p < 24 := by
    obtain ⟨hf,hxp⟩ := mem_filter.mp hp
    have f : p.card = 4 := (mem_filter.mp hf).2
    by_contra! full
    have sat : ((p.card:ℝ)-1)*z.w p = 24*(p.card:ℝ)-81-δ := by
      rw [f]
      norm_num
      linarith [a.cap4 p hf]
    have one (q) (hq : q ∈ z.G) : (p ∩ q).card = 1 :=
      regular a p (mem_filter.mp hf).1 sat q (mem_filter.mp hq).1 (fg_ne a hf hq)
    have lo : (∑ _i ∈ p, (1:ℕ)) < ∑ i ∈ p, deg z.G i :=
      sum_lt_sum (fun i _ => card_pos.mpr (a.cover i)) ⟨x,hxp,double⟩
    rw [row,sum_congr rfl one] at lo
    simp [f,a.h] at lo
  have b := sum_lt_sum_of_nonempty (card_pos.mp has) lt
  rw [← mul_sum,sum_const,nsmul_eq_mul] at b
  unfold load deg
  linarith

private theorem double_floor (ed : δ = 3/5) (x : Site) (two : deg z.G x = 2) :
    2 ≤ deg z.F x := by
  have cap := quint_cap a ed x
  rw [two] at cap
  norm_num at cap
  have lo : (1 : ℝ) ≤ deg z.F x := by linarith [z.parts x,a.tight x,four_cap a ed x]
  have lo' : 1 ≤ deg z.F x := by exact_mod_cast lo
  have strict := strict_cap a ed x two.ge lo'
  by_contra! fail
  rw [show deg z.F x = 1 by omega] at strict
  norm_num at strict
  linarith [z.parts x,a.tight x]

private theorem singleton_floor (ed : δ = 3/5) (x : Site) (one : deg z.G x = 1) :
    3 ≤ deg z.F x := by
  have cap := quint_cap a ed x
  rw [one] at cap
  norm_num at cap
  have lo : (3 : ℝ) ≤ deg z.F x := by linarith [z.parts x,a.tight x,four_cap a ed x]
  exact_mod_cast lo

/-- A heavy quint without a triple would require twelve rather than
eleven incidences from fours. -/
private theorem next_triple (ed : δ = 3/5) (q : Edge) (hq : q ∈ z.G)
    (heavy : 5*z.w q = 48) : ∃ y ∈ q, 3 ≤ deg z.G y := by
  have one := sat_quint a ed hq heavy
  have fsum : (∑ x ∈ q, deg z.F x) = 11 := by
    have single (p) (hp : p ∈ z.F) := one p (mem_filter.mp hp).1 (fg_ne a hp hq).symm
    rw [row,sum_congr rfl single]
    simp [a.t]
  have gsum : (∑ x ∈ q, deg z.G x) = 8 := by
    have single (p) (hp : p ∈ z.G.erase q) :=
      one p (mem_filter.mp (mem_of_mem_erase hp)).1 (mem_erase.mp hp).1.symm
    rw [row,← sum_erase_add z.G (fun p => (q ∩ p).card) hq,sum_congr rfl single]
    simp [a.hq q hq,card_erase_of_mem hq,a.h]
  by_contra! fail
  have need (x) (hx : x ∈ q) : 4 ≤ deg z.F x + deg z.G x := by
    have lo : 0 < deg z.G x := card_pos.mpr (a.cover x)
    have hi := fail x hx
    by_cases one : deg z.G x = 1
    · have := singleton_floor a ed x one
      omega
    have := double_floor a ed x (by omega)
    omega
  have impossible := sum_le_sum need
  rw [sum_add_distrib,fsum,gsum] at impossible
  norm_num [a.hq q hq] at impossible


/-- Two distinct omitted heavy quints leave two others whose intersection
already contains both triple sites. Neither of these can be heavy. -/
private theorem lights :
    ∃ c ∈ z.G, ∃ d ∈ z.G, c ≠ d ∧ 5*z.w c ≤ 36 ∧ 5*z.w d < 48 ∧
      5*(z.w c + z.w d) = 72 ∧ δ = 3/5 := by
  obtain ⟨x,hx⟩ := triple a
  obtain ⟨b,hb,xb,xe,wb,ed⟩ := missing a hx
  obtain ⟨y,yb,hy⟩ := next_triple a ed b hb wb
  obtain ⟨p,hp,yp,ye,wp,_⟩ := missing a hy
  have bp : b ≠ p := fun e => yp (e ▸ yb)
  have xy : x ≠ y := fun e => xb (e.symm ▸ yb)
  have p' : p ∈ z.G.erase b := mem_erase.mpr ⟨bp.symm,hp⟩
  let r := (z.G.erase b).erase p
  have card : r.card = 2 := by
    simp [r,card_erase_of_mem p',card_erase_of_mem hb,a.h]
  obtain ⟨c,d,cd,re⟩ := card_eq_two.mp card
  have c' : c ∈ r := by simp [re]
  have d' : d ∈ r := by simp [re]
  have on (q : Edge) (hq : q ∈ r) : q ∈ z.G ∧ x ∈ q ∧ y ∈ q := by
    obtain ⟨qp,h⟩ := mem_erase.mp hq
    obtain ⟨qb,qg⟩ := mem_erase.mp h
    exact ⟨qg,xe q qg qb,ye q qg qp⟩
  obtain ⟨cg,xc,yc⟩ := on c c'
  obtain ⟨dg,xd,yd⟩ := on d d'
  have both : 2 ≤ (c ∩ d).card := by
    have sub : ({x,y} : Edge) ⊆ c ∩ d := by simp [insert_subset_iff,xc,yc,xd,yd]
    simpa [xy] using card_le_card sub
  have wc : 5*z.w c < 48 := by
    by_contra! fail
    have one := sat_quint a ed cg (by linarith [a.cap5 c cg]) d (mem_filter.mp dg).1 cd
    omega
  have wd : 5*z.w d < 48 := by
    by_contra! fail
    have one := sat_quint a ed dg (by linarith [a.cap5 d dg]) c (mem_filter.mp cg).1 cd.symm
    rw [inter_comm] at one
    omega
  have sum : 5*(z.w c + z.w d) = 72 := by
    have step : (∑ q ∈ r, z.w q) + z.w p = ∑ q ∈ z.G.erase b, z.w q :=
      sum_erase_add (z.G.erase b) z.w p'
    rw [re,sum_pair cd] at step
    linarith [sum_erase_add z.G z.w hb,a.H]
  rcases le_total (z.w c) (z.w d) with h|h
  · exact ⟨c,cg,d,dg,cd,by linarith,wd,sum,ed⟩
  · exact ⟨d,dg,c,cg,cd.symm,by linarith,wc,by linarith,ed⟩


/-- A tight degree-four star requires at least eight units of high load.
The two small repetition counts use the available high-edge slots. -/
private theorem four_load (x : Site) (four : deg z.F x = 4) : 8 ≤ load z.G z.w x := by
  by_contra! fail
  let A := star z.F x
  have ident : load z.G z.w x = 4 + z.D A := by
    have eq := z.high_load x
    rw [four,slack,a.tight x] at eq
    norm_num at eq
    change load z.G z.w x = 4 + z.D (star z.F x)
    linarith
  have small : z.D A ≤ 10 := by linarith
  have paid : z.repeatCost A + z.highCost A ≤ 3*z.D A := z.pay _ (filter_subset _ _)
  have r : (10-z.D A) * (lost z.F x : ℝ) ≤ z.repeatCost A :=
    (z.local_repeat x z.deficit small).1
  by_cases zero : lost z.F x = 0
  · have b : (2:ℝ) * load z.G z.w x ≤ z.highCost A := by
      simpa using z.high_lower x 2 (by omega)
    rw [zero] at r
    norm_num at r
    linarith
  by_cases one : lost z.F x = 1
  · have b : load z.G z.w x ≤ z.highCost A := by
      simpa using z.high_lower x 1 (by omega)
    rw [one] at r
    norm_num at r
    linarith
  have more : (2:ℝ) ≤ lost z.F x := by exact_mod_cast (show 2 ≤ lost z.F x by omega)
  linarith [mul_le_mul_of_nonneg_left more (show 0 ≤ 10-z.D A by linarith),z.high_nonneg A]

omit a in
private theorem on_one (x : Site) (one : deg z.G x = 1)
    {q : Edge} (hq : q ∈ z.G) (hx : x ∈ q) : load z.G z.w x = z.w q := by
  have sub : ({q} : Family) ⊆ star z.G x :=
    singleton_subset_iff.mpr (mem_filter.mpr ⟨hq,hx⟩)
  have eq := eq_of_subset_of_card_le sub (by rw [card_singleton]; exact one.le)
  rw [load,← eq,sum_singleton]

private theorem finish (c : Edge) (hc : c ∈ z.G) (d : Edge) (hd : d ∈ z.G)
    (cd : c ≠ d) (wc : 5*z.w c ≤ 36) (wd : 5*z.w d < 48)
    (sum : 5*(z.w c + z.w d) = 72) (ed : δ = 3/5) : False := by
  have low (x : Site) : 6 + (if x ∈ c then 2 else 0) + (if x ∈ d then 1 else 0) ≤
      deg z.F x + 3 * deg z.G x := by
    have pos : 0 < deg z.G x := card_pos.mpr (a.cover x)
    have tight := (z.parts x).trans (a.tight x)
    have cap := four_cap a ed x
    by_cases one : deg z.G x = 1
    · have base := singleton_floor a ed x one
      by_cases xc : x ∈ c
      · have xd : x ∉ d := fun xd => by
          have sub : ({c,d} : Family) ⊆ star z.G x :=
            insert_subset (mem_filter.mpr ⟨hc,xc⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hd,xd⟩))
          have impossible := card_le_card sub
          change (star z.G x).card = 1 at one
          simp [one,cd] at impossible
        have eq := on_one x one hc xc
        have gt : 5 ≤ deg z.F x := by
          by_contra! fail
          have few : (deg z.F x : ℝ) ≤ 3 := by
            have ne : deg z.F x ≠ 4 := fun e => by linarith [four_load a x e]
            exact_mod_cast (show deg z.F x ≤ 3 by omega)
          linarith
        rw [ite_eq_left xc,ite_eq_right xd]
        omega
      rw [ite_eq_right xc]
      by_cases xd : x ∈ d
      · have gt : 4 ≤ deg z.F x := by
          by_contra! fail
          have few : (deg z.F x : ℝ) ≤ 3 := by exact_mod_cast (show deg z.F x ≤ 3 by omega)
          linarith [on_one x one hd xd]
        rw [ite_eq_left xd]
        omega
      rw [ite_eq_right xd]
      omega
    by_cases two : deg z.G x = 2
    · have base := double_floor a ed x two
      by_cases xc : x ∈ c
      · rw [ite_eq_left xc]
        by_cases xd : x ∈ d
        · have sub : ({c,d} : Family) ⊆ star z.G x :=
            insert_subset (mem_filter.mpr ⟨hc,xc⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hd,xd⟩))
          have eq : ({c,d} : Family) = star z.G x := by
            apply eq_of_subset_of_card_le sub
            simpa [cd,deg] using two.le
          have high : load z.G z.w x = z.w c + z.w d := by rw [load,← eq,sum_pair cd]
          have gt : 3 ≤ deg z.F x := by
            by_contra! fail
            have strict := strict_cap a ed x two.ge (by omega)
            rw [show deg z.F x = 2 by omega] at strict
            norm_num at strict
            linarith
          rw [ite_eq_left xd]
          omega
        rw [ite_eq_right xd]
        omega
      rw [ite_eq_right xc]
      split <;> omega
    split_ifs <;> omega
  have total := sum_le_sum (s := (univ : Edge)) (fun x _ => low x)
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,(totals a).1,(totals a).2,
    a.hq c hc,a.hq d hd] at total
  omega

end FourQ

/-- The tight eleven-four, four-quint pattern is impossible even at
total mass 81, assuming every site belongs to a quint. -/
theorem four_quints (z : Model) (t : z.F.card = 11) (h : z.G.card = 4)
    (hq : ∀ q ∈ z.G, q.card = 5) (tight : ∀ x, load z.s z.w x = 24)
    (cover : ∀ x, (star z.G x).Nonempty) (δ : ℝ) (δ0 : 0 ≤ δ)
    (H : (∑ q ∈ z.G, z.w q) = 36-4*δ) (cap5 : ∀ q ∈ z.G, 4*z.w q ≤ 39-δ)
    (cap4 : ∀ p ∈ z.F, 3*z.w p ≤ 15-δ)
    (charge : ∀ p ∈ z.s, (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) +
      ((p.card:ℝ)-1)*z.w p ≤ 24*(p.card:ℝ)-81-δ)
    (pos : ∀ p ∈ z.s, 0 < z.w p) : False := by
  have a : FourQ.Data z δ := ⟨t,h,hq,tight,cover,δ0,H,cap5,cap4,charge,pos⟩
  obtain ⟨c,hc,d,hd,cd,wc,wd,sum,ed⟩ := FourQ.lights a
  exact FourQ.finish a c hc d hd cd wc wd sum ed

#print axioms four_quints

end Stars15.Model
