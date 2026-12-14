module

public import Stars022.Physical15
public import Stars022.Small15

@[expose] public section

-- FourQ15.lean
section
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


end Stars15.Model
end

-- Three15.lean
section
open Finset
namespace Stars15.Model

variable (z : Model)

/-- Each repeated contact has two orders. Here parity also follows from
the degree-square formula, since the sum of the degrees is even. -/
private theorem three_parity (t : z.F.card = 11) (bd : ordered z.F ≤ 3) :
    ordered z.F ≤ 2 := by
  have four : ∀ p ∈ z.F, p.card = 4 := fun _ hp => (mem_filter.mp hp).2
  have inter : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
    fun p hp q hq => z.hi p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  have eq : (∑ x, deg z.F x * deg z.F x) = (∑ x, deg z.F x) +
      2 * ∑ x, deg z.F x * (deg z.F x - 1) / 2 := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have le : deg z.F x ≤ 11 := (card_le_card (show star z.F x ⊆ z.F from
      filter_subset _ _)).trans t.le
    generalize deg z.F x = n at le ⊢
    interval_cases n <;> decide
  rw [ordered_eq _ four inter,sum_deg _ four,t] at eq
  omega

/-- A repeated pair weighs at least 13/2 in the small-deficit case.
The global budget therefore allows just one unordered unit. -/
private theorem three_ordered (t : z.F.card = 11) (d : z.D z.F ≤ 7/2) :
    ordered z.F ≤ 2 := by
  have pair (p : Edge) (hp : p ∈ z.F) (q : Edge) (hq : q ∈ z.F) :
      13 * (extra p q : ℝ) ≤ 2 * ((extra p q : ℝ) * z.w p) +
        2 * ((extra p q : ℝ) * z.w q) := by
    by_cases he : p = q
    · simp [extra,he]
    have sub : ({p,q} : Family) ⊆ z.F := by simp [insert_subset_iff,hp,hq]
    have cost : (∑ u ∈ ({p,q} : Family), (5-z.w u)) ≤ z.D z.F :=
      sum_le_sum_of_subset_of_nonneg sub (fun u hu _ => z.deficit u hu)
    rw [sum_pair he] at cost
    have gap : 0 ≤ 2*z.w p + 2*z.w q - 13 := by linarith only [d,cost]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (extra p q)) gap]
  have flip : (∑ p ∈ z.F, ∑ q ∈ z.F, (extra p q : ℝ) * z.w p) = z.repeatCost z.F := by
    rw [sum_comm,repeatCost]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    by_cases h : p = q
    · subst q; rfl
    · simp only [extra,ite_eq_right h,ite_eq_right (Ne.symm h),inter_comm q p]
  have total := sum_le_sum fun p hp => sum_le_sum (pair p hp)
  simp only [sum_add_distrib,← mul_sum,flip,← Nat.cast_sum] at total
  change 13 * (ordered z.F : ℝ) ≤ 2 * z.repeatCost z.F + 2 * z.repeatCost z.F at total
  apply z.three_parity t
  by_contra! bad
  have four : (4 : ℝ) ≤ ordered z.F := by exact_mod_cast (show 4 ≤ ordered z.F by omega)
  linarith only [d,four,total,z.pay z.F Subset.rfl,z.high_nonneg z.F]

/-- Even one omitted site uses at least 5/2 four-deficit and 3/2 slack. -/
private theorem three_omitted (cap : z.D z.F + z.S ≤ 10) (d : z.D z.F ≤ 7/2)
    (x : Site) (empty : star z.G x = ∅) (five : 5 ≤ deg z.F x) :
    1 ≤ lost z.F x ∧ 4 ≤ z.D z.F + z.S := by
  have one : 1 ≤ lost z.F x := by have := z.min_lost x; omega
  have le := z.local_le x
  have small : z.D (star z.F x) ≤ 10 := by linarith only [le,cap,z.S_nonneg]
  have rep := (z.local_repeat x z.deficit small).1
  have unit : (1 : ℝ) ≤ lost z.F x := by exact_mod_cast one
  have dx : 5 ≤ 2 * z.D (star z.F x) := by
    linarith only [rep,mul_le_mul_of_nonneg_left unit (sub_nonneg.mpr small),
      z.pay (star z.F x) (filter_subset _ _),z.high_nonneg (star z.F x)]
  have e := z.high_load x
  rw [load,empty,sum_empty] at e
  have f : deg z.F x = 5 := by
    by_contra bad
    have six : (6 : ℝ) ≤ deg z.F x := by exact_mod_cast (show 6 ≤ deg z.F x by omega)
    linarith only [e,le,d,six,z.slack_nonneg x]
  rw [f] at e
  norm_num at e
  exact ⟨one,by linarith only [e,le,dx,z.slack_le x]⟩

/-- Pairwise intersection with no common triple saves at least three
incidences in the union. Its complement consists of omitted sites. -/
private theorem three_union (h : z.G.card = 3) (big : 24 < ∑ q ∈ z.G, z.w q) :
    ∃ u : Edge, 18 ≤ u.card + (∑ q ∈ z.G, q.card) ∧
      ∀ x ∈ u, star z.G x = ∅ := by
  obtain ⟨a,b,c,hab,hac,hbc,hg⟩ := card_eq_three.mp h
  have ha : a ∈ z.s := (mem_filter.mp (show a ∈ z.G by simp [hg])).1
  have hb : b ∈ z.s := (mem_filter.mp (show b ∈ z.G by simp [hg])).1
  have hc : c ∈ z.s := (mem_filter.mp (show c ∈ z.G by simp [hg])).1
  obtain ⟨x,hx⟩ := z.hi a ha c hc
  obtain ⟨y,hy⟩ := z.hi b hb c hc
  obtain ⟨hxa,hxc⟩ := mem_inter.mp hx
  obtain ⟨hyb,hyc⟩ := mem_inter.mp hy
  have ne : x ≠ y := by
    rintro rfl
    have all : star z.G x = z.G := by
      apply filter_true_of_mem
      intro p hp
      simp only [hg,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    have gl := z.parts x
    have non : 0 ≤ load z.F z.w x :=
      sum_nonneg fun p hp => z.hw p (mem_filter.mp (mem_filter.mp hp).1).1
    rw [show load z.G z.w x = ∑ q ∈ z.G, z.w q by rw [load,all]] at gl
    linarith only [gl,non,big,z.hc x]
  have sub : ({x,y} : Edge) ⊆ (a ∪ b) ∩ c := by
    simp [insert_subset_iff,hxa,hyb,hxc,hyc]
  have two : 2 ≤ ((a ∪ b) ∩ c).card := by simpa [ne] using card_le_card sub
  refine ⟨univ \ ((a ∪ b) ∪ c),?_,?_⟩
  · have one := card_pos.mpr (z.hi a ha b hb)
    have := card_union_add_card_inter a b
    have := card_union_add_card_inter (a ∪ b) c
    have eq : (∑ q ∈ z.G, q.card) = a.card + b.card + c.card := by
      simp [hg,hab,hac,hbc,add_assoc]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,eq]
    omega
  intro i hi
  have hout := (mem_sdiff.mp hi).2
  apply filter_false_of_mem
  intro p hp
  simp only [hg,mem_insert,mem_singleton] at hp
  simp only [mem_union,not_or] at hout
  rcases hp with rfl|rfl|rfl <;> tauto

/-- Three high edges leave at least two omitted sites. If the rank sum
is fifteen they leave three, exceeding the total possible repeated contacts.
Otherwise even one omitted site exceeds the combined slack and deficit. -/
theorem three_outside (t : z.F.card = 11) (h : z.G.card = 3)
    (big : 24 < ∑ q ∈ z.G, z.w q) (cap : z.D z.F + z.S ≤ 10)
    (low : (∑ q ∈ z.G, q.card) ≤ 16) (d : z.D z.F ≤ 7/2)
    (alt : (∑ q ∈ z.G, q.card) ≤ 15 ∨ z.D z.F + z.S ≤ 7/2)
    (out : ∀ x, star z.G x = ∅ → 5 ≤ deg z.F x) : False := by
  obtain ⟨u,hu,hmiss⟩ := z.three_union h big
  have localBound (x : Site) (hx : x ∈ u) :=
    z.three_omitted cap d x (hmiss x hx) (out x (hmiss x hx))
  rcases alt with few | small
  · have one := sum_le_sum (s := u) fun x hx => (localBound x hx).1
    rw [sum_const,smul_eq_mul,mul_one] at one
    have upper : (∑ x ∈ u, lost z.F x) ≤ ∑ x, lost z.F x := sum_le_sum_of_subset (subset_univ u)
    have j := z.three_ordered t d
    have := small_lost z.F j
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < u.card by omega)
  linarith only [small,(localBound x hx).2]

end Stars15.Model
end

-- Sparse15.lean
section
open Finset
namespace Stars15.Model

variable (z : Model)

/-- At three high edges the only possible ranks are 5,5,5 and 5,5,6.
At four high edges the loads are tight. A nonquint forces the deficit
down to 53/8 or less, leaving the all-quint boundary to four_quints. -/
theorem no_eleven (t : z.F.card = 11) (pos : ∀ p ∈ z.s, 0 < z.w p)
    (bound : z.s.card ≤ 15) (full : z.s.card = 15 → ∀ x, load z.s z.w x = 24) : False := by
  have acc := z.accounting
  norm_num [t] at acc
  have b := z.balance
  have pn := z.P_nonneg
  have dn := z.delta_nonneg
  have dd := z.d_nonneg
  have sn := z.S_nonneg
  have sz := z.sizes
  have rc := z.ranks_card
  have minq : 2 ≤ z.Q.card := by
    by_contra! fail
    have low := z.upper_const 1 (by omega)
    norm_num at low
    linarith
  have ming : 3 ≤ z.G.card := by
    by_contra! fail
    have cnt : (z.G.card:ℝ) ≤ 2 := by exact_mod_cast (show z.G.card ≤ 2 by omega)
    linarith [z.high_count]
  have cap : z.D z.F + z.S ≤ 10 := by linarith
  by_cases three : z.G.card = 3
  · have big : 24 < z.H := by linarith
    have out := z.outside_five (by linarith)
    by_cases zero : z.N.card = 0
    · obtain ⟨prem,_,sum⟩ := z.all_quints zero
      have bd := z.upper_const 3 (by omega)
      norm_num at bd
      exact z.three_outside t three big cap (by omega) (by linarith) (Or.inl (by omega)) out
    have q2 : z.Q.card = 2 := by omega
    obtain ⟨q,hq,r,_,p,m,sum⟩ := z.mixed (by omega)
    norm_num [q2] at m sum
    have c : 13/2 + z.D z.F ≤ z.w q := by linarith
    have qw := z.hw q (z.high_in hq)
    have sext : q.card = 6 := by
      by_contra! fail
      have ge : (7:ℝ) ≤ q.card := by exact_mod_cast (show 7 ≤ q.card by omega)
      have pc : 2*z.w q ≤ z.P := by
        rw [p]
        exact mul_le_mul_of_nonneg_right (by linarith) qw
      linarith
    norm_num [sext] at p
    exact z.three_outside t three big cap (by omega) (by linarith) (Or.inr (by linarith)) out
  have h : z.G.card = 4 := by omega
  have tight := full (by omega)
  have zS := z.total_tight tight
  by_cases zero : z.N.card = 0
  · obtain ⟨prem,quints,_⟩ := z.all_quints zero
    have eq : z.H = 36-4*z.delta := by linarith
    exact z.four_quints t h quints tight (z.high_cover tight (by linarith)) z.delta dn eq
      (fun p hp => z.quint_cap p hp (quints p hp)) z.four_cap z.edge_charge pos
  have low := z.upper_const 3 (by omega)
  norm_num at low
  exact z.small_eleven t tight (by linarith)

/-- The fully supported sparse endpoint, including mass exactly 81.
The cardinality and full-load conditions concern the original edges
after discarding any auxiliary columns. -/
theorem sparse_le_nine (pos : ∀ p ∈ z.s, 0 < z.w p)
    (bound : z.s.card ≤ 15)
    (tight : z.s.card = 15 → ∀ x, load z.s z.w x = 24) : z.F.card ≤ 9 := by
  have a := z.no_ten fun p hp => pos p (z.in_s hp)
  have b : z.F.card ≠ 11 := fun h => z.no_eleven h pos bound tight
  by_contra! h
  exact z.high_cases (by omega) bound tight

end Stars15.Model

namespace Stars15

/-- Literal version independent of Model, in the 81/24 normalization. -/
theorem sparse_real (s : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (hw : ∀ p ∈ s, 0 < w p)
    (hm : 81 ≤ ∑ p ∈ s, w p)
    (hc : ∀ x, (∑ p ∈ s with x ∈ p, w p) ≤ 24)
    (hs : s.card ≤ 15)
    (ht : s.card = 15 → ∀ x, (∑ p ∈ s with x ∈ p, w p) = 24) :
    (s.filter (fun p => p.card = 4)).card ≤ 9 := by
  let z : Model := ⟨s,w,hi,fun p hp => (hw p hp).le,hm,hc⟩
  exact z.sparse_le_nine hw hs ht

end Stars15
end

-- Frame15.lean
section
open Finset
namespace Stars15.Inverse

def old (z : Model) : Edge := univ.filter fun x => 0 < deg z.F x

structure Frame (z : Model) : Prop where
  nine : z.F.card = 9
  twelve : (old z).card = 12
  three : ∀ x ∈ old z, deg z.F x = 3
  five : ∀ p ∈ z.F, z.w p = 5
  linear : ∀ p ∈ z.F, ∀ q ∈ z.s, p ≠ q → (p ∩ q).card = 1
  high : ∀ q ∈ z.G, q.card = 5
  total : ∑ q ∈ z.G, z.w q = 36
  positive : ∀ q ∈ z.s, 0 < z.w q
  tight : ∀ x, load z.s z.w x = 24

def Rigidity : Prop := ∀ z : Model, (∀ q ∈ z.s, 0 < z.w q) → Frame z
end Stars15.Inverse
end

-- Lines15.lean
section
open Finset
namespace Stars15.Inverse

theorem incidences (A : Family) (P : Edge) (w : Edge → ℕ) :
    (∑ p ∈ A, (P ∩ p).card * w p) = ∑ x ∈ P, ∑ p ∈ star A x, w p := by
  simp only [star,sum_filter]
  rw [sum_comm (s := P)]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]

theorem incidences_one (A : Family) (P : Edge) :
    (∑ p ∈ A, (P ∩ p).card) = ∑ x ∈ P, deg A x := by
  simpa [deg] using incidences A P (fun _ => 1)

theorem load_sum (A : Family) (P : Edge) (w : Edge → ℝ) :
    (∑ p ∈ A, ((P ∩ p).card : ℝ) * w p) = ∑ x ∈ P, load A w x := by
  simp only [load,star,sum_filter]
  rw [sum_comm (s := P)]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]

variable {z : Model}

theorem inside {p : Edge} (hp : p ∈ z.F) : p ⊆ old z := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hx⟩⟩⟩

namespace Frame
variable (h : Frame z)
include h

theorem high_load (x : Site) :
    load z.G z.w x = if x ∈ old z then 9 else 24 := by
  have e : load z.F z.w x = (deg z.F x : ℝ) * 5 := by
    unfold load deg
    rw [sum_congr (show star z.F x = star z.F x from rfl) (fun p hp => h.five p (mem_filter.mp hp).1),sum_const,nsmul_eq_mul]
  have l := z.parts x
  rw [h.tight x,e] at l
  split
  · next hx => rw [h.three x hx] at l; norm_num at l; linarith
  · next hx =>
      have zero : deg z.F x = 0 := by simpa [old] using hx
      rw [zero] at l
      simpa using l

theorem nine_hits (P : Edge) :
    (∑ p ∈ z.F, (P ∩ p).card) = (P ∩ old z).card * 3 := by
  rw [incidences_one]
  have eq (x : Site) (_hx : x ∈ P) : deg z.F x = if x ∈ old z then 3 else 0 := by
    split
    · exact h.three _ (by assumption)
    · next hx => simpa [old] using hx
  rw [sum_congr rfl eq,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]

theorem three_old (q : Edge) (hq : q ∈ z.G) : (q ∩ old z).card = 3 := by
  have e := h.nine_hits q
  have one (p : Edge) (hp : p ∈ z.F) : (q ∩ p).card = 1 := by
    have a : p.card = 4 := (mem_filter.mp hp).2
    have b := h.high q hq
    rw [inter_comm]
    exact h.linear p hp q (mem_filter.mp hq).1 (by grind)
  rw [sum_congr rfl one,sum_const,smul_eq_mul,h.nine] at e
  omega

theorem parallel (q : Edge) (hq : q ∈ z.G) (x : Site) (hx : x ∈ old z)
    (xq : x ∈ q) (y : Site) (hy : y ∈ old z) (yq : y ∉ q) :
    ∃ p ∈ star z.F x, y ∈ p := by
  let U := (star z.F x).biUnion (fun p => p.erase x)
  have info (p : Edge) (hp : p ∈ star z.F x) : p ∈ z.F ∧ x ∈ p := mem_filter.mp hp
  have unique (p : Edge) (hp : p ∈ star z.F x) (r : Edge) (hr : r ∈ z.s)
      (xr : x ∈ r) (ne : p ≠ r) :
      Disjoint (p.erase x) r := by
    have one := h.linear p (info p hp).1 r hr ne
    intro t ht ht' i hi
    obtain ⟨ix,ip⟩ := mem_erase.mp (ht hi)
    exact (ix (card_le_one.mp one.le i (mem_inter.mpr ⟨ip,ht' hi⟩)
      x (mem_inter.mpr ⟨(info p hp).2,xr⟩))).elim
  have dis : Set.PairwiseDisjoint (↑(star z.F x) : Set Edge) (fun p => p.erase x) := by
    intro p hp r hr ne
    exact (unique p hp r (mem_filter.mp (info r hr).1).1 (info r hr).2 ne).mono_right
      (erase_subset _ _)
  have sub : U ⊆ old z \ q := by
    intro i hi
    obtain ⟨p,hp,ip⟩ := mem_biUnion.mp hi
    have a : p.card = 4 := (mem_filter.mp (info p hp).1).2
    have b := h.high q hq
    exact mem_sdiff.mpr ⟨inside (info p hp).1 (mem_erase.mp ip).2,
      disjoint_left.mp (unique p hp q (mem_filter.mp hq).1 xq (by grind)) ip⟩
  have count (p : Edge) (hp : p ∈ star z.F x) : (p.erase x).card = 3 := by
    rw [card_erase_of_mem (info p hp).2,show p.card = 4 from (mem_filter.mp (info p hp).1).2]
  have eq : U = old z \ q := by
    apply eq_of_subset_of_card_le sub
    have d : (star z.F x).card = 3 := h.three x hx
    have k := card_sdiff_add_card_inter (old z) q
    rw [inter_comm,h.three_old q hq,h.twelve] at k
    unfold U
    rw [card_biUnion dis,sum_congr rfl count,sum_const,smul_eq_mul,d]
    omega
  have uy : y ∈ U := eq.symm ▸ mem_sdiff.mpr ⟨hy,yq⟩
  obtain ⟨p,hp,py⟩ := mem_biUnion.mp uy
  exact ⟨p,hp,(mem_erase.mp py).2⟩

end Frame
end Stars15.Inverse
end
