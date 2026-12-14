module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import Stars022.Lines15
public import Stars022.Physical15

@[expose] public section

-- Compatible15.lean
section
open Finset
namespace Stars15.Inverse.Frame
variable {z : Model} (h : Frame z)
include h

theorem all_old (P : Edge) (size : P.card = 4) (hits : ∀ q ∈ z.s, (P ∩ q).Nonempty) :
    P ⊆ old z := by
  by_contra bad
  have low (p : Edge) (hp : p ∈ z.F) : 1 ≤ (P ∩ p).card :=
    card_pos.mpr (hits p (mem_filter.mp hp).1)
  have a := sum_le_sum low
  have b := h.nine_hits P
  rw [sum_const,smul_eq_mul,h.nine,b] at a
  have c := card_sdiff_add_card_inter P (old z)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (P \ old z).card by
    exact card_pos.mpr (sdiff_nonempty.mpr bad))
  have pos : 0 < (P \ old z).card := card_pos.mpr ⟨t,ht⟩
  have th : (P ∩ old z).card = 3 := by omega
  have one : (P \ old z).card = 1 := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P ∩ old z).card by omega)
  obtain ⟨xp,xo⟩ := mem_inter.mp hx
  have eq (p : Edge) (hp : p ∈ z.F) : (P ∩ p).card = 1 := by
    symm
    exact (sum_eq_sum_iff_of_le low).mp (by rw [sum_const,smul_eq_mul,h.nine,b,th]) p hp
  have covered (q : Edge) (hq : q ∈ z.G) : x ∈ q ∨ t ∈ q := by
    obtain ⟨y,hy⟩ := hits q (mem_filter.mp hq).1
    obtain ⟨yp,yq⟩ := mem_inter.mp hy
    by_cases yo : y ∈ old z
    · left
      by_contra xq
      obtain ⟨p,ph,px⟩ := h.parallel q hq y yo yq x xo xq
      obtain ⟨pf,py⟩ := mem_filter.mp ph
      have yx := card_le_one.mp (eq p pf).le y (mem_inter.mpr ⟨yp,py⟩) x (mem_inter.mpr ⟨xp,px⟩)
      exact xq (yx ▸ yq)
    · right
      have yt := card_le_one.mp one.le y (mem_sdiff.mpr ⟨yp,yo⟩) t ht
      exact yt ▸ yq
  have gap : (∑ q ∈ z.G, z.w q) ≤ load z.G z.w x + load z.G z.w t := by
    simp only [load,star,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    have w := z.hw q (mem_filter.mp hq).1
    rcases covered q hq with u | u <;> simp [u] <;> split <;> linarith
  rw [h.total,h.high_load,h.high_load,ite_eq_left xo,ite_eq_right (mem_sdiff.mp ht).2] at gap
  norm_num at gap

theorem compatible_four (P : Edge) (size : P.card = 4) (hits : ∀ q ∈ z.s, (P ∩ q).Nonempty) :
    P ∈ z.F := by
  have sub := h.all_old P size hits
  have one (q : Edge) (hq : q ∈ z.G) : (P ∩ q).card = 1 := by
    have low (r : Edge) (hr : r ∈ z.G) : z.w r ≤ ((P ∩ r).card : ℝ) * z.w r := by
      apply le_mul_of_one_le_left (z.hw r (mem_filter.mp hr).1)
      exact_mod_cast (show 1 ≤ (P ∩ r).card from card_pos.mpr (hits r (mem_filter.mp hr).1))
    have a := (sum_eq_sum_iff_of_le low).mp (by
      rw [h.total,load_sum]
      have row (x : Site) (hx : x ∈ P) : load z.G z.w x = 9 := by rw [h.high_load,ite_eq_left (sub hx)]
      rw [sum_congr rfl row,sum_const,nsmul_eq_mul,size]
      norm_num) q hq
    have b : ((P ∩ q).card : ℝ) = 1 := by
      apply mul_right_cancel₀ (h.positive q (mem_filter.mp hq).1).ne'
      rw [one_mul,← a]
    exact_mod_cast b
  have pair (x : Site) (hx : x ∈ P) (y : Site) (hy : y ∈ P) (ne : y ≠ x) :
      1 ≤ deg (star z.F x) y := by
    have hi := h.high_load x
    rw [ite_eq_left (sub hx)] at hi
    obtain ⟨q,hq⟩ := (star z.G x).nonempty_of_sum_ne_zero (f := z.w)
      (by change load z.G z.w x ≠ 0; linarith)
    obtain ⟨g,xq⟩ := mem_filter.mp hq
    have yq : y ∉ q := fun he => ne (card_le_one.mp (one q g).le y (mem_inter.mpr ⟨hy,he⟩)
      x (mem_inter.mpr ⟨hx,xq⟩))
    obtain ⟨p,hp,yp⟩ := h.parallel q g x (sub hx) xq y (sub hy) yq
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,yp⟩⟩
  have lower (x : Site) (hx : x ∈ P) : 6 ≤ ∑ p ∈ star z.F x, (P ∩ p).card := by
    rw [incidences_one,← add_sum_erase P _ hx]
    have self : deg (star z.F x) x = 3 := by
      have s : star (star z.F x) x = star z.F x := by ext; simp [star]
      unfold deg
      rw [s]
      exact h.three x (sub hx)
    have u := sum_le_sum (s := P.erase x) (fun y hy => pair x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,size] at u
    omega
  have sq := sum_le_sum lower
  rw [sum_const,smul_eq_mul,size,← incidences] at sq
  by_contra absent
  have upper (p : Edge) (hp : p ∈ z.F) :
      (P ∩ p).card * (P ∩ p).card + 3 ≤ 4 * (P ∩ p).card := by
    have a := card_pos.mpr (hits p (mem_filter.mp hp).1)
    have b : (P ∩ p).card < 4 := by
      by_contra! hh
      have l : P ∩ p = P := eq_of_subset_of_card_le inter_subset_left (by omega)
      have r : P ∩ p = p := eq_of_subset_of_card_le inter_subset_right
        (by rw [show p.card = 4 from (mem_filter.mp hp).2]; exact hh)
      exact absent ((l.symm.trans r).symm ▸ hp)
    generalize (P ∩ p).card = m at *
    interval_cases m <;> decide
  have high := sum_le_sum upper
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.nine,← mul_sum,h.nine_hits,inter_eq_left.mpr sub,size] at high
  omega

theorem transfer {w : Model} (s : z.s ⊆ w.s) : w.F = z.F := by
  ext p
  constructor
  · intro hp
    obtain ⟨ps,sz⟩ := mem_filter.mp hp
    exact h.compatible_four p sz fun q hq => w.hi p ps q (s hq)
  · intro hp
    obtain ⟨ps,sz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨s ps,sz⟩

end Stars15.Inverse.Frame
end

-- Grid15.lean
section
open Finset
namespace Stars15.Inverse

def rows (z : Model) : Family := z.G.image (fun q => q ∩ old z)
def newSites (z : Model) := univ \ old z
def missed (z : Model) (q : Edge) := newSites z \ q

namespace Frame
variable {z : Model} (h : Frame z)
include h

theorem row_size (r : Edge) (hr : r ∈ rows z) : r.card = 3 := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
  exact h.three_old q hq

theorem outside_size : (newSites z).card = 3 := by
  rw [newSites,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.twelve]

theorem omit_one (q : Edge) (hq : q ∈ z.G) : (missed z q).card = 1 := by
  have partition : q ∩ newSites z = q \ old z := by ext; simp [newSites]
  have a := card_sdiff_add_card_inter q (old z)
  have b := card_sdiff_add_card_inter (newSites z) q
  rw [h.high q hq,h.three_old q hq] at a
  rw [inter_comm,partition,h.outside_size] at b
  unfold missed
  omega

theorem row_id (q : Edge) (g : q ∈ z.G) (r : Edge) (hr : r ∈ rows z) (x : Site)
    (hx : x ∈ r) : x ∈ q ↔ q ∩ old z = r := by
  obtain ⟨e,ge,rfl⟩ := mem_image.mp hr
  obtain ⟨xe,xo⟩ := mem_inter.mp hx
  constructor
  · intro xq
    symm
    apply eq_of_subset_of_card_le _ (by rw [h.three_old q g,h.three_old e ge])
    intro y hy
    obtain ⟨ye,yo⟩ := mem_inter.mp hy
    apply mem_inter.mpr
    refine ⟨?_,yo⟩
    by_contra yq
    obtain ⟨p,hp,py⟩ := h.parallel q g x xo xq y yo yq
    obtain ⟨pf,xp⟩ := mem_filter.mp hp
    have a : p.card = 4 := (mem_filter.mp pf).2
    have b := h.high e ge
    have one := h.linear p pf e (mem_filter.mp ge).1 (by grind)
    exact yq ((card_le_one.mp one.le x (mem_inter.mpr ⟨xp,xe⟩) y (mem_inter.mpr ⟨py,ye⟩)) ▸ xq)
  · intro eq
    rw [← eq] at hx
    exact (mem_inter.mp hx).1

theorem row_sum (r : Edge) (hr : r ∈ rows z) :
    ∑ q ∈ z.G with q ∩ old z = r, z.w q = 9 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < r.card by rw [h.row_size r hr]; decide)
  have s : z.G.filter (fun q => q ∩ old z = r) = star z.G x := by
    ext q
    simp only [star,mem_filter]
    exact and_congr_right fun hq => (h.row_id q hq r hr x hx).symm
  have xo : x ∈ old z := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp hr
    exact (mem_inter.mp hx).2
  rw [s]
  exact (h.high_load x).trans (ite_eq_left xo)

theorem four_rows : (rows z).card = 4 := by
  have same : (∑ r ∈ rows z, ∑ q ∈ z.G with q ∩ old z = r, z.w q) = ∑ q ∈ z.G, z.w q := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    have u : q ∩ old z ∈ rows z := mem_image_of_mem _ hq
    simp [u]
  rw [sum_congr rfl h.row_sum,sum_const,nsmul_eq_mul,h.total] at same
  have count : ((rows z).card : ℝ) = 4 := by linarith
  exact_mod_cast count

theorem col_sum (x : Site) (hx : x ∈ newSites z) :
    ∑ q ∈ z.G with x ∉ q, z.w q = 12 := by
  have split := sum_filter_add_sum_filter_not z.G (fun p => x ∈ p) z.w
  have hi := h.high_load x
  rw [ite_eq_right (mem_sdiff.mp hx).2] at hi
  unfold load star at hi
  rw [hi,h.total] at split
  linarith

theorem grid (q : Edge) (g : q ∈ z.G) :
    ∃ r ∈ rows z, ∃ x ∈ newSites z, q = r ∪ (newSites z).erase x := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (h.omit_one q g)
  have xm : x ∈ missed z q := by rw [hx]; simp
  refine ⟨q ∩ old z,mem_image_of_mem _ g,x,(mem_sdiff.mp xm).1,?_⟩
  ext i
  have hiff : (i ∉ old z ∧ i ∉ q) ↔ i = x := by
    simpa [missed,newSites] using (show i ∈ missed z q ↔ i = x by rw [hx]; simp)
  simp only [newSites,mem_union,mem_inter,mem_erase,mem_sdiff,mem_univ,true_and,ne_eq]
  tauto

end Frame
end Stars15.Inverse
end

-- Nine15.lean
section
open Finset
namespace Stars15.Inverse

private theorem incident_sum (z : Model) (p : Edge) :
    (∑ x ∈ p, load z.s z.w x) = ∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q := by
  simp only [load, star, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]

private theorem capacity (z : Model) (p : Edge) :
    (∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q) ≤ (p.card : ℝ) * 24 := by
  rw [← incident_sum, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => z.hc x

private theorem at_least_four (z : Model) (p : Edge) (hp : p ∈ z.s) :
    4 ≤ p.card := by
  have bound : (∑ q ∈ z.s, z.w q) ≤ (p.card : ℝ) * 24 := by
    refine le_trans ?_ (capacity z p)
    apply sum_le_sum
    intro q hq
    have one : (1 : ℝ) ≤ (p ∩ q).card := by exact_mod_cast card_pos.mpr (z.hi p hp q hq)
    exact le_mul_of_one_le_left (z.hw q hq) one
  by_contra! small
  have three : (p.card : ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
  linarith only [bound, three, z.hm]

/-- Each four can save at most five units against charging every edge at rank five.
Nine fours exhaust all savings, so every term in this bound must be sharp. -/
private theorem sharp (z : Model) (few : z.F.card ≤ 9) :
    z.F.card = 9 ∧ (∑ q ∈ z.s, z.w q) = 81 ∧
    (∀ x, load z.s z.w x = 24) ∧
    (∀ q ∈ z.s, 5 * z.w q = (q.card : ℝ) * z.w q + if q.card = 4 then 5 else 0) := by
  have term (q : Edge) (hq : q ∈ z.s) :
      5 * z.w q ≤ (q.card : ℝ) * z.w q + if q.card = 4 then 5 else 0 := by
    by_cases eq : q.card = 4
    · have nn := z.deficit q (mem_filter.mpr ⟨hq,eq⟩)
      norm_num [eq]
      linarith only [nn]
    · have low := at_least_four z q hq
      have five : (5 : ℝ) ≤ q.card := by exact_mod_cast (show 5 ≤ q.card by omega)
      rw [ite_eq_right eq, add_zero]
      exact mul_le_mul_of_nonneg_right five (z.hw q hq)
  have total := incident_sum z univ
  simp only [univ_inter] at total
  have bound : (∑ x, load z.s z.w x) ≤ 360 := by
    calc
      _ ≤ ∑ _x : Site, (24 : ℝ) := sum_le_sum fun x _ => z.hc x
      _ = _ := by norm_num [Site]
  have bonus : (∑ q ∈ z.s, if q.card = 4 then (5 : ℝ) else 0) = (z.F.card : ℝ) * 5 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  have lim : (z.F.card : ℝ) ≤ 9 := by exact_mod_cast few
  have cost := sum_le_sum term
  rw [← mul_sum, sum_add_distrib, bonus, ← total] at cost
  have nine : (z.F.card : ℝ) = 9 := by linarith only [lim, cost, bound, z.hm]
  have mass : (∑ q ∈ z.s, z.w q) = 81 := by linarith only [lim, cost, bound, z.hm]
  have full : (∑ x, load z.s z.w x) = 360 := by linarith only [lim, cost, bound, z.hm]
  refine ⟨by exact_mod_cast nine, mass, ?_, ?_⟩
  · intro x
    have eq : (∑ y, load z.s z.w y) = ∑ _y : Site, (24 : ℝ) := by
      rw [full]
      norm_num [Site]
    exact (sum_eq_sum_iff_of_le (fun y _ => z.hc y)).mp eq x (mem_univ x)
  · apply (sum_eq_sum_iff_of_le term).mp
    rw [← mul_sum, sum_add_distrib, bonus, ← total, full, nine, mass]
    norm_num

private theorem single_meets (z : Model) (pos : ∀ q ∈ z.s, 0 < z.w q)
    (five : ∀ p ∈ z.F, z.w p = 5) (p : Edge) (hp : p ∈ z.F) :
    ∀ q ∈ z.s, p ≠ q → (p ∩ q).card = 1 := by
  obtain ⟨ps, rank⟩ := mem_filter.mp hp
  have term (q : Edge) (hq : q ∈ z.s) :
      z.w q + (if p = q then 15 else 0) ≤ ((p ∩ q).card : ℝ) * z.w q := by
    by_cases eq : p = q
    · subst q
      norm_num [rank, five p hp]
    · rw [ite_eq_right eq, add_zero]
      have one : (1 : ℝ) ≤ (p ∩ q).card := by exact_mod_cast card_pos.mpr (z.hi p ps q hq)
      exact le_mul_of_one_le_left (z.hw q hq) one
  have eq := (sum_eq_sum_iff_of_le term).mp (by
    refine le_antisymm (sum_le_sum term) ?_
    refine (capacity z p).trans ?_
    rw [sum_add_distrib, rank]
    norm_num [ps]
    linarith only [z.hm])
  intro q hq ne
  have h := eq q hq
  rw [ite_eq_right ne, add_zero] at h
  have hit : ((p ∩ q).card : ℝ) = 1 :=
    mul_right_cancel₀ (pos q hq).ne' (by rw [one_mul, ← h])
  exact_mod_cast hit

private theorem frame_degrees (z : Model) (nine : z.F.card = 9)
    (five : ∀ p ∈ z.F, z.w p = 5) (tight : ∀ x, load z.s z.w x = 24)
    (lin : ∀ p ∈ z.F, ∀ q ∈ z.s, p ≠ q → (p ∩ q).card = 1) :
    (old z).card = 12 ∧ ∀ x ∈ old z, deg z.F x = 3 := by
  have four (p : Edge) (hp : p ∈ z.F) : p.card = 4 := (mem_filter.mp hp).2
  have no_extra (p : Edge) (hp : p ∈ z.F) (q : Edge) (hq : q ∈ z.s) : extra p q = 0 := by
    by_cases eq : p = q
    · simp [extra,eq]
    · simp [extra,eq,lin p hp q hq eq]
  have ord : ordered z.F = 0 := sum_eq_zero fun p hp =>
    sum_eq_zero fun q hq => no_extra p hp q (mem_filter.mp hq).1
  have high : z.highCost z.F = 0 := sum_eq_zero fun p hp =>
    sum_eq_zero fun q hq => by rw [no_extra p hp q (mem_filter.mp hq).1, Nat.cast_zero, zero_mul]
  have lost_total := sum_lost z.F four
  rw [ord] at lost_total
  have small (x : Site) : deg z.F x ≤ 3 := by
    by_contra! big
    have lost_x : lost z.F x ≤ ∑ y, lost z.F y :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
    have h := (z.high_lower x 1 (by omega)).trans (z.high_total x)
    have nn : 0 ≤ load z.G z.w x :=
      sum_nonneg fun q hq => z.hw q (mem_filter.mp (mem_filter.mp hq).1).1
    rw [high,Nat.cast_one,one_mul] at h
    have g0 := le_antisymm h nn
    have fload : load z.F z.w x = (deg z.F x : ℝ) * 5 := by
      unfold load deg
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun p hp => five p (mem_filter.mp hp).1
    have part := z.parts x
    rw [tight, g0, add_zero, fload] at part
    have a : (deg z.F x : ℝ) < 5 := by linarith only [part]
    have b : (4 : ℝ) < deg z.F x := by linarith only [part]
    have hi : deg z.F x < 5 := by exact_mod_cast a
    have lo : 4 < deg z.F x := by exact_mod_cast b
    omega
  have sum := sum_deg z.F four
  have sq := ordered_eq z.F four (fun p hp q hq =>
    z.hi p (mem_filter.mp hp).1 q (mem_filter.mp hq).1)
  rw [nine] at sum
  rw [nine,ord] at sq
  have row (x : Site) (_ : x ∈ univ) :
      deg z.F x * deg z.F x ≤ 3 * deg z.F x := Nat.mul_le_mul_right _ (small x)
  have eq := (sum_eq_sum_iff_of_le row).mp (by rw [sq, ← mul_sum, sum]; norm_num)
  have three (x : Site) (hx : x ∈ old z) : deg z.F x = 3 :=
    Nat.eq_of_mul_eq_mul_right (mem_filter.mp hx).2 (eq x (mem_univ x))
  refine ⟨?_,three⟩
  have cnt : (∑ x, deg z.F x) = (old z).card * 3 := by
    calc
      _ = ∑ x ∈ old z, deg z.F x := by
        symm
        apply sum_subset (filter_subset _ _)
        intro x hx out
        exact Nat.eq_zero_of_not_pos fun h => out (mem_filter.mpr ⟨hx,h⟩)
      _ = ∑ _x ∈ old z, 3 := sum_congr rfl three
      _ = _ := by simp
  omega

theorem nine_frame (z : Model) (pos : ∀ q ∈ z.s, 0 < z.w q) (few : z.F.card ≤ 9) :
    Frame z := by
  obtain ⟨nine, mass, tight, term⟩ := sharp z few
  have five (p : Edge) (hp : p ∈ z.F) : z.w p = 5 := by
    obtain ⟨ps, rank⟩ := mem_filter.mp hp
    have h := term p ps
    norm_num [rank] at h
    linarith only [h]
  have high (q : Edge) (hq : q ∈ z.G) : q.card = 5 := by
    obtain ⟨qs, rank⟩ := mem_filter.mp hq
    have h := term q qs
    rw [ite_eq_right (show q.card ≠ 4 by omega),add_zero] at h
    exact_mod_cast (mul_right_cancel₀ (pos q qs).ne' h.symm : (q.card : ℝ) = 5)
  have total : (∑ q ∈ z.G, z.w q) = 36 := by
    have split : (∑ q ∈ z.F, z.w q) + (∑ q ∈ z.G, z.w q) = ∑ q ∈ z.s, z.w q := by
      unfold Model.F Model.G
      rw [sum_filter,sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro q hq
      have := at_least_four z q hq
      by_cases eq : q.card = 4
      · simp [eq]
      · simp [eq,show 4 < q.card by omega]
    rw [sum_congr rfl five, sum_const, nsmul_eq_mul, nine, mass] at split
    norm_num at split
    linarith only [split]
  have lin := single_meets z pos five
  obtain ⟨twelve,three⟩ := frame_degrees z nine five tight lin
  exact ⟨nine,twelve,three,five,lin,high,total,pos,tight⟩

end Stars15.Inverse
end

-- Reduce15.lean
section
open Finset
namespace Stars15.Inverse

/- Adapted from Mills018.Completion.Tight27. The objective counts original types on fifteen labels. -/
private def Intersecting (s : Family) := ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty
private noncomputable def spot (s : Family) (w : Edge → ℝ) (x : Site) :=
  ∑ p ∈ s, if x ∈ p then w p else 0

/- The elimination step follows L14.Sparse. The objective counts original
patterns only. Artificial singleton columns fill unused block capacity. -/
private theorem sum_star (s : Finset Edge) (w : Edge → ℝ) (i : Fin 15) :
    spot s w i = ∑ p ∈ s.filter (fun p => i ∈ p), w p := by
  simp only [spot, sum_filter]

private theorem direction (credit : Finset Edge) (s : Finset Edge) (hlarge : 15 < s.card) :
    ∃ d : Edge → ℝ, (∃ p ∈ s, d p ≠ 0) ∧ (∀ i, spot s d i = 0) ∧
      (∑ p ∈ s.filter (· ∈ credit), d p) ≤ 0 := by
  classical
  let incidence (p : Edge) (i : Fin 15) : ℝ := if i ∈ p then 1 else 0
  have dependent : ¬ LinearIndepOn ℝ incidence (s : Set Edge) := by
    intro independent
    change LinearIndependent ℝ (fun p : s => incidence p) at independent
    exact (not_le_of_gt hlarge) (by simpa [Module.finrank_pi] using
      independent.fintype_card_le_finrank)
  rw [linearIndepOn_finset_iff] at dependent
  push Not at dependent
  obtain ⟨d, hzero, p, hp, hdp⟩ := dependent
  have hload (i : Fin 15) : spot s d i = 0 := by
    have hcoord := congrFun hzero i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, incidence,
      mul_ite, mul_one, mul_zero, Pi.zero_apply, spot] using hcoord
  by_cases hsum : (∑ p ∈ s.filter (· ∈ credit), d p) ≤ 0
  · exact ⟨d, ⟨p, hp, hdp⟩, hload, hsum⟩
  · refine ⟨fun p => -d p, ⟨p, hp, neg_ne_zero.mpr hdp⟩, ?_, ?_⟩
    · intro i
      rw [sum_star, sum_neg_distrib, ← sum_star s d i, hload i, neg_zero]
    · rw [sum_neg_distrib]
      exact neg_nonpos.mpr (le_of_lt (lt_of_not_ge hsum))

/-- Shrink a positive support to at most fifteen members without losing credited mass or changing loads. -/
private theorem reduce_scored (credit : Finset Edge) (s : Finset Edge) (w : Edge → ℝ)
    (hn : ∀ p ∈ s, p.Nonempty) (hw : ∀ p ∈ s, 0 < w p) :
    ∃ (t : Finset Edge) (v : Edge → ℝ), t ⊆ s ∧ t.card ≤ 15 ∧
      (∀ p ∈ t, 0 < v p) ∧ (∑ p ∈ s.filter (· ∈ credit), w p) ≤ (∑ p ∈ t.filter (· ∈ credit), v p) ∧
      ∀ i, spot t v i = spot s w i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with | _ s ih
  by_cases hs : s.card ≤ 15
  · exact ⟨s, w, Subset.rfl, hs, hw, le_rfl, fun _ => rfl⟩
  obtain ⟨d, hd, hdload, hdsum⟩ := direction credit s (lt_of_not_ge hs)
  let decreasing := s.filter (fun p => 0 < d p)
  have hdecreasing : decreasing.Nonempty := by
    by_contra h
    obtain ⟨p, hp, hdp⟩ := hd
    obtain ⟨i, hi⟩ := hn p hp
    have nonpos (q : Edge) (hq : q ∈ s) : d q ≤ 0 := by
      apply le_of_not_gt
      intro hdq
      exact h ⟨q, mem_filter.mpr ⟨hq, hdq⟩⟩
    have negative : spot s d i < 0 := calc
      _ < ∑ q ∈ s, (0 : ℝ) := by
        apply sum_lt_sum
        · intro q hq
          by_cases hqi : i ∈ q
          · simp [hqi, nonpos q hq]
          · simp [hqi]
        · exact ⟨p, hp, by simpa [hi] using lt_of_le_of_ne (nonpos p hp) hdp⟩
      _ = 0 := by simp
    exact (ne_of_lt negative) (hdload i)
  obtain ⟨p, hp, smallest⟩ := exists_min_image decreasing (fun q => w q / d q) hdecreasing
  obtain ⟨hps, hpd⟩ := mem_filter.mp hp
  let step := w p / d p
  have hstep : 0 < step := div_pos (hw p hps) hpd
  let v (q : Edge) := w q - step * d q
  have hv (q : Edge) (hq : q ∈ s) : 0 ≤ v q := by
    apply sub_nonneg.mpr
    by_cases hqd : 0 < d q
    · exact (le_div_iff₀ hqd).mp (smallest q (mem_filter.mpr ⟨hq, hqd⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hstep.le (le_of_not_gt hqd)).trans (hw q hq).le
  have hvp : v p = 0 := by
    simp [v, step, div_mul_cancel₀ _ (ne_of_gt hpd)]
  let t := s.filter (fun q => 0 < v q)
  have ht : t ⊂ s := (ssubset_iff_of_subset (filter_subset _ _)).2
    ⟨p, hps, by simp [hvp]⟩
  have eraseZeros (f : Edge → ℝ) (hf : ∀ q ∈ s, v q = 0 → f q = 0) :
      (∑ q ∈ t, f q) = ∑ q ∈ s, f q := by
    apply sum_subset (filter_subset _ _)
    intro q hq hqt
    have hnonpos : v q ≤ 0 := le_of_not_gt fun hpos => hqt (mem_filter.mpr ⟨hq, hpos⟩)
    exact hf q hq (le_antisymm hnonpos (hv q hq))
  have mass : (∑ q ∈ s.filter (· ∈ credit), w q) ≤ ∑ q ∈ t.filter (· ∈ credit), v q := by
    have same : (∑ q ∈ t.filter (· ∈ credit), v q) = ∑ q ∈ s.filter (· ∈ credit), v q := by
      conv_lhs => rw [sum_filter]
      conv_rhs => rw [sum_filter]
      exact eraseZeros (fun q => if q ∈ credit then v q else 0) (fun q _ h => by simp [h])
    rw [same]
    simp only [v, sum_sub_distrib, ← mul_sum]
    linarith [mul_nonpos_of_nonneg_of_nonpos hstep.le hdsum]
  have loads (i : Fin 15) : spot t v i = spot s w i := calc
    _ = spot s v i := eraseZeros _ (fun q _ hq => by simp [hq])
    _ = _ := by
      simp only [sum_star, v, sum_sub_distrib, ← mul_sum]
      rw [← sum_star s d i, hdload i, mul_zero, sub_zero]
  obtain ⟨u, z, hus, hu, hz, hmass, hloads⟩ :=
    ih t ht v (fun q hq => hn q (ht.subset hq)) (fun q hq => (mem_filter.mp hq).2)
  exact ⟨u, z, hus.trans ht.subset, hu, hz, mass.trans hmass, fun i => (hloads i).trans (loads i)⟩


/-- A distribution can be replaced on a subset without losing mass.
If all fifteen places are used, every spot is tight. -/
private theorem tight_sparse {C : ℝ} (s : Finset Edge) (w : Edge → ℝ) (hi : Intersecting s)
    (hw : ∀ p ∈ s, 0 < w p) (hm : C < ∑ p ∈ s, w p) (hc : ∀ i, spot s w i ≤ C) :
    ∃ (t : Finset Edge) (v : Edge → ℝ), t ⊆ s ∧ t.card ≤ 15 ∧
      (∀ p ∈ t, 0 < v p) ∧ (∑ p ∈ s, w p) ≤ (∑ p ∈ t, v p) ∧
      (∀ i, spot t v i ≤ C) ∧ (t.card = 15 → ∀ i, spot t v i = C) := by
  classical
  have noSingle (i : Fin 15) : ({i} : Edge) ∉ s := by
    intro h
    have full : spot s w i = ∑ p ∈ s, w p := by
      apply sum_congr rfl
      intro p hp
      have on : i ∈ p := by
        obtain ⟨x,hx⟩ := hi {i} h p hp
        obtain ⟨he,hxp⟩ := mem_inter.mp hx
        exact mem_singleton.mp he ▸ hxp
      exact ite_eq_left on
    linarith [hc i]
  let extra : Finset Edge := univ.filter (fun p => ∃ i, p = {i} ∧ spot s w i < C)
  have mem {p} : p ∈ extra ↔ ∃ i, p = {i} ∧ spot s w i < C := by simp [extra]
  have dis : Disjoint s extra := by
    apply disjoint_left.mpr
    intro p hp he
    obtain ⟨i,rfl,_⟩ := mem.mp he
    exact noSingle i hp
  let u := s ∪ extra
  let a (p : Edge) := if p ∈ s then w p else ∑ i ∈ p, (C - spot s w i)
  have on (p) (hp : p ∈ s) : a p = w p := ite_eq_left hp
  have unit (i : Fin 15) : a {i} = C - spot s w i := by simp [a,noSingle]
  have pos (p) (hp : p ∈ u) : p.Nonempty ∧ 0 < a p := by
    rcases mem_union.mp hp with h | h
    · exact ⟨by simpa using hi p h p h, by rw [on p h]; exact hw p h⟩
    obtain ⟨i,rfl,h⟩ := mem.mp h
    exact ⟨singleton_nonempty i,by rw [unit]; linarith⟩
  have filled (i) : spot u a i = C := by
    have h : (∑ p ∈ s, if i ∈ p then a p else 0) = spot s w i := by
      apply sum_congr rfl
      intro p hp
      rw [on p hp]
    rw [spot,show u = s ∪ extra from rfl,sum_union dis,h]
    have other (p : Edge) (hp : p ∈ extra) (ne : p ≠ {i}) : (if i ∈ p then a p else 0) = 0 := by
      apply ite_eq_right
      obtain ⟨j,rfl,_⟩ := mem.mp hp
      intro hj
      exact ne (by rw [mem_singleton.mp hj])
    by_cases small : spot s w i < C
    · rw [sum_eq_single_of_mem {i} (mem.mpr ⟨i,rfl,small⟩) other, ite_eq_left (mem_singleton_self i),unit]
      ring
    have absent : ({i} : Edge) ∉ extra := by simpa [extra] using small
    rw [sum_eq_zero (fun p hp => other p hp (fun eq => absent (eq ▸ hp)))]
    linarith [hc i]
  obtain ⟨t,v,_,size,hv,more,same⟩ := reduce_scored s u a
    (fun p hp => (pos p hp).1) (fun p hp => (pos p hp).2)
  have old : u.filter (· ∈ s) = s := by ext p; simp [u]
  rw [old,sum_congr rfl on] at more
  let r := t.filter (· ∈ s)
  have sub : r ⊆ t := filter_subset _ _
  refine ⟨r,v,fun p hp => (mem_filter.mp hp).2,(card_le_card sub).trans size,
    fun p hp => hv p (sub hp),more,?_,?_⟩
  · intro i
    rw [← filled i,← same i]
    apply sum_le_sum_of_subset_of_nonneg sub
    intro p hp _
    split_ifs <;> first | exact le_rfl | exact (hv p hp).le
  · intro h i
    rw [eq_of_subset_of_card_le sub (size.trans h.ge),same i,filled i]

theorem reduce_positive (w : Model) (pos : ∀ p ∈ w.s, 0 < w.w p) :
    ∃ z : Model, z.s ⊆ w.s ∧ (∀ p ∈ z.s, 0 < z.w p) ∧ z.s.card ≤ 15 ∧
      (z.s.card = 15 → ∀ x, load z.s z.w x = 24) ∧
      (∑ p ∈ w.s, w.w p) ≤ ∑ p ∈ z.s, z.w p := by
  have eq (s : Family) (a : Edge → ℝ) (x : Site) : load s a x = spot s a x := by
    simp only [load,star,spot,sum_filter]
  obtain ⟨t,v,sub,card,pv,more,hc,tight⟩ :=
    tight_sparse (C:=24) w.s w.w w.hi pos (by linarith [w.hm])
      (fun i => (eq w.s w.w i) ▸ w.hc i)
  exact ⟨⟨t,v,(fun p hp q hq => w.hi p (sub hp) q (sub hq)),
    fun p hp => (pv p hp).le, w.hm.trans more,
    fun x => (eq t v x).le.trans (hc x)⟩, sub,pv,card,
    fun ht i => (eq t v i).trans (tight ht i),more⟩

end Stars15.Inverse
end

-- Integer15.lean
section
open Finset
namespace Stars15.Inverse

/-- At the exact ratio, one of the nine rank-four types has multiplicity
    5k/24. Repeated blocks and empty blocks are allowed in the input. -/
theorem integer_necessity (h : Rigidity) {v k : ℕ}
    (hv : 2 ≤ v) (hk : 0 < k) (hr : 8 * v = 27 * k)
    (B : Fin 15 → Finset (Fin v)) (cap : ∀ i, (B i).card ≤ k)
    (cover : ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) : 24 ∣ k := by
  let P (x : Fin v) : Edge := univ.filter fun i => x ∈ B i
  let A := univ.image P
  let n (p : Edge) := (univ.filter fun x => P x = p).card
  have support (x : Fin v) : P x ∈ A := mem_image_of_mem P (mem_univ x)
  have common (x y : Fin v) : ∃ i, x ∈ B i ∧ y ∈ B i := by
    by_cases he : x = y
    · subst y
      let z : Fin v := ⟨if x.val = 0 then 1 else 0, by split <;> omega⟩
      have hxz : x ≠ z := by
        intro e
        have := congrArg Fin.val e
        dsimp [z] at this
        split at this <;> omega
      obtain ⟨i, hi, _⟩ := cover x z hxz
      exact ⟨i, hi, hi⟩
    · exact cover x y he
  have meet : ∀ p ∈ A, ∀ q ∈ A, (p ∩ q).Nonempty := by
    intro p hp q hq
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    obtain ⟨y, _, rfl⟩ := mem_image.mp hq
    obtain ⟨i, hx, hy⟩ := common x y
    exact ⟨i, mem_inter.mpr ⟨by simp [P, hx], by simp [P, hy]⟩⟩
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let w (p : Edge) : ℝ := 24 * (n p : ℝ) / k
  have positive : ∀ p ∈ A, 0 < w p := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    have hn : 0 < n (P x) := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, rfl⟩⟩
    unfold w
    positivity
  have count (T : Family) :
      (∑ p ∈ T, w p) = 24 * ((univ.filter fun x => P x ∈ T).card : ℝ) / k := by
    have hf : (∑ p ∈ T, n p) = (univ.filter fun x => P x ∈ T).card :=
      sum_card_fiberwise_eq_card_filter univ T P
    simp only [w, ← sum_div, ← mul_sum, ← Nat.cast_sum, hf]
  have mass : 81 ≤ ∑ p ∈ A, w p := by
    rw [count, le_div_iff₀ hk']
    simp only [support, filter_true, card_univ, Fintype.card_fin]
    have hr' : 8 * (v : ℝ) = 27 * (k : ℝ) := by exact_mod_cast hr
    linarith
  have loads : ∀ i, load A w i ≤ 24 := by
    intro i
    have same : (univ.filter fun x => P x ∈ star A i) = B i := by
      ext x
      simp only [star, mem_filter, mem_univ, support, true_and]
      simp [P]
    rw [load, count, same, div_le_iff₀ hk']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap i) (by norm_num)
  let z : Model := ⟨A, w, meet, fun p hp => (positive p hp).le, mass, loads⟩
  have frame : Frame z := h z positive
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < z.F.card by rw [frame.nine]; decide)
  have hw : 24 * (n p : ℝ) / k = 5 := frame.five p hp
  have eq : 24 * n p = 5 * k := by exact_mod_cast (div_eq_iff hk'.ne').mp hw
  omega

end Stars15.Inverse
end

-- Construct15.lean
section
open Finset
namespace Stars15.Inverse

/- Point types of the 2011 de Heer–Muir (81,24,2) cover in the La Jolla
   archive. The lists give the block indices containing one point, grouped
   by identical incidence. The first nine are affine-plane point stars. -/
private def seed : Fin 21 → List ℕ := ![
  [0,1,2,3], [0,4,5,6], [0,7,8,9],
  [1,4,7,10], [1,6,8,11], [2,4,9,11],
  [2,5,8,10], [3,5,7,11], [3,6,9,10],
  [0,10,11,12,13], [0,10,11,12,14], [0,10,11,13,14],
  [1,5,9,12,13], [1,5,9,12,14], [1,5,9,13,14],
  [2,6,7,12,13], [2,6,7,12,14], [2,6,7,13,14],
  [3,4,8,12,13], [3,4,8,12,14], [3,4,8,13,14]]

private def copies : Fin 21 → ℕ :=
  ![5,5,5,5,5,5,5,5,5, 2,5,2, 3,5,1, 3,1,5, 4,1,4]

private theorem seed_size : ∑ j, copies j = 81 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem seed_load : ∀ i : Fin 15,
    (∑ j ∈ univ.filter (fun j => i.val ∈ seed j), copies j) = 24 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem seed_meet : ∀ j l : Fin 21, ∃ i : Fin 15,
    i.val ∈ seed j ∧ i.val ∈ seed l := by decide +kernel

/-- Replicate every point of the 81-point cover the same number of times. -/
theorem construct {v k : ℕ} (hk : 0 < k) (hr : 8*v = 27*k) (h : 24 ∣ k) :
    ∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      (∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) := by
  obtain ⟨a, rfl⟩ := h
  have hv : 81 * a = v := by omega
  let X := Σ j : Fin 21, Fin (copies j * a)
  have card : Fintype.card X = v := by
    simp only [X, Fintype.card_sigma, Fintype.card_fin, ← sum_mul, seed_size, hv]
  let e : X ≃ Fin v := Fintype.equivFinOfCardEq card
  let part (i : Fin 15) := (univ.filter fun j => i.val ∈ seed j).sigma
    (fun j => (univ : Finset (Fin (copies j * a))))
  let B (i : Fin 15) := (part i).map e.toEmbedding
  refine ⟨B, ?_, ?_⟩
  · intro i
    unfold B part
    rw [Finset.card_map, Finset.card_sigma]
    simp [← sum_mul, seed_load]
  · intro x y _
    obtain ⟨i, hx, hy⟩ := seed_meet (e.symm x).1 (e.symm y).1
    refine ⟨i, mem_map.mpr ⟨e.symm x, ?_, e.apply_symm_apply x⟩,
      mem_map.mpr ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, mem_univ _⟩
    · exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩, mem_univ _⟩

end Stars15.Inverse
end

-- Inverse15.lean
section
open Finset
namespace Stars15.Inverse

/-- The remaining common premise, stated explicitly for integration with the
    sparse proof. No reduction or inverse lemma is needed from that proof. -/
def SparseCeiling : Prop := ∀ z : Model, (∀ p ∈ z.s, 0 < z.w p) →
    z.s.card ≤ 15 → (z.s.card = 15 → ∀ x, load z.s z.w x = 24) → z.F.card ≤ 9

theorem restore (bound : SparseCeiling) : Rigidity := by
  intro w pos
  obtain ⟨z,sub,pv,card,tight,_⟩ := reduce_positive w pos
  have sparse := nine_frame z pv (bound z pv card tight)
  exact nine_frame w pos (by rw [sparse.transfer sub,sparse.nine])

theorem Frame.mass {z : Model} (h : Frame z) : ∑ q ∈ z.s, z.w q = 81 := by
  have lo (p : Edge) (hp : p ∈ z.s) : 4 ≤ p.card := by
    have c : 81 ≤ (p.card : ℝ) * 24 := by
      apply z.hm.trans
      calc
        _ ≤ ∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q := by
          apply sum_le_sum
          intro q hq
          apply le_mul_of_one_le_left (z.hw q hq)
          exact_mod_cast (show 1 ≤ (p ∩ q).card from card_pos.mpr (z.hi _ hp _ hq))
        _ ≤ _ := by
          rw [load_sum,← nsmul_eq_mul,← sum_const]
          exact sum_le_sum fun x _ => z.hc x
    by_contra! lt
    have v : (p.card : ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
    linarith
  have allS : z.F ∪ z.G = z.s := by
    ext p
    simp only [Model.F,Model.G,mem_union,mem_filter]
    exact ⟨fun e => e.elim And.left And.left, fun a =>
      (lo p a).eq_or_lt.elim (fun e => Or.inl ⟨a,e.symm⟩) (fun e => Or.inr ⟨a,e⟩)⟩
  have dis : Disjoint z.F z.G := by
    simp only [Model.F, Model.G, disjoint_left, mem_filter]
    grind
  have split := sum_union dis (f := z.w)
  rw [allS,sum_congr (show z.F = z.F from rfl) h.five,sum_const,nsmul_eq_mul,h.nine,h.total] at split
  norm_num at split
  exact split

theorem ceiling (bound : SparseCeiling) (s : Family) (w : Edge → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (hw : ∀ p ∈ s, 0 ≤ w p) (hc : ∀ x, (∑ p ∈ s with x ∈ p, w p) ≤ 24) :
    ∑ p ∈ s, w p ≤ 81 := by
  by_contra! big
  let t := s.filter fun p => 0 < w p
  have sub : t ⊆ s := filter_subset _ _
  have same : ∑ p ∈ t, w p = ∑ p ∈ s, w p := by
    apply sum_subset sub
    intro p hp out
    exact le_antisymm (not_lt.mp fun u => out (mem_filter.mpr ⟨hp,u⟩)) (hw p hp)
  have cap (x : Site) : load t w x ≤ 24 := by
    refine le_trans ?_ (hc x)
    apply sum_le_sum_of_subset_of_nonneg
    · exact filter_subset_filter _ sub
    · exact fun p hp _ => hw p (mem_filter.mp hp).1
  let z : Model := ⟨t,w,fun p hp q hq => hi p (sub hp) q (sub hq),fun p hp => hw p (sub hp),
    by rw [same]; exact big.le,cap⟩
  have mass : ∑ p ∈ t, w p = 81 := (restore bound z (fun p hp => (mem_filter.mp hp).2)).mass
  exact big.ne (mass.symm.trans same)

theorem exact_ratio (bound : SparseCeiling) (v k : ℕ) (hv : 2 ≤ v) (hk : 0 < k)
    (hr : 8*v = 27*k) :
    (∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
       (∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)) ↔ 24 ∣ k := by
  constructor
  · rintro ⟨B,cap,cover⟩
    exact integer_necessity (restore bound) hv hk hr B cap cover
  · exact construct hk hr

end Stars15.Inverse
end
