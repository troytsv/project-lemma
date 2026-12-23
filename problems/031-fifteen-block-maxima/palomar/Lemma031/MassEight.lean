module

public import Lemma031.TripleEight

@[expose] public section

open Finset
namespace Stars15.Envelope
namespace Original
def fours (s : Family) := s.filter fun p => p.card = 4
def short (s F : Family) := (triples s F).filter fun p => p.card = 4

variable {s F : Family} {w : Edge → ℝ}

theorem short_form {p : Edge} {d : Site} (hp : p ∈ short s F)
    (dp : d ∈ p) (out : d ∉ active F) : p = insert d (active F ∩ p) := by
  obtain ⟨ht,pc⟩ := mem_filter.mp hp
  have b := (mem_filter.mp ht).2
  symm
  exact eq_of_subset_of_card_le (insert_subset dp inter_subset_right)
    (by rw [card_insert_of_notMem (fun h => out (mem_inter.mp h).1),b,pc])

end Original
open Original

/-- Only F is required to lie in the actual support. -/
structure Selection (s F : Family) (w : Edge → ℝ) (k : ℝ) : Prop where
  hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty
  pos : ∀ p ∈ s, 0 ≤ w p
  cap : ∀ x, load s w x ≤ k
  dense : 10*k < 3 * ∑ p ∈ s, w p
  sub : F ⊆ s
  eight : F.card = 8
  four : ∀ p ∈ F, p.card = 4
  linear : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1
  lim : ∀ x : Site, deg F x ≤ 3

namespace Selection
def close (F : Family) : Family := insert (univ.filter fun x : Site => deg F x = 2) F

variable {s F : Family} {w : Edge → ℝ} {k : ℝ} (h : Selection s F w k)
include h

theorem frame : Rows (close F) ∧ (∀ x, deg (close F) x ≤ 3) ∧
    active (close F) = active F ∧ (active F).card = 12 := by
  obtain ⟨_,_,_,r,c,a,b,_⟩ := completeEight F h.eight h.four h.linear h.lim
  exact ⟨r,c,a,b⟩

theorem hits {p : Edge} (hp : p ∈ triples s F) :
    ∀ q ∈ close F, ((active F ∩ p) ∩ q).Nonempty := by
  obtain ⟨ps,pc⟩ := mem_filter.mp hp
  intro q hq
  exact card_pos.mp (tripleEight F h.eight h.four h.linear h.lim p pc
    (fun r hr => h.hi p ps r (h.sub hr)) q hq).ge

theorem parts {p q : Edge} (hp : p ∈ triples s F) (hq : q ∈ triples s F) :
    active F ∩ p = active F ∩ q ∨ Disjoint (active F ∩ p) (active F ∩ q) :=
  h.frame.1.parallel h.frame.2.1 (mem_filter.mp hp).2 (h.hits hp)
    (mem_filter.mp hq).2 (h.hits hq)

theorem min_active {p : Edge} (hp : p ∈ s) : 3 ≤ (active F ∩ p).card := by
  have hit := trim_hits (F := F) (P := p) (fun q hq => h.hi p hp q (h.sub hq))
  have lo := sum_le_sum (s := F) (fun q hq => (show 1 ≤ ((active F ∩ p) ∩ q).card
    from card_pos.mpr (hit q hq)))
  rw [sum_const,smul_eq_mul,h.eight,Inverse.incidences_one] at lo
  have up := sum_le_sum (s := active F ∩ p) (fun x _ => h.lim x)
  rw [sum_const,smul_eq_mul] at up
  omega

theorem many : 4 * (∑ p ∈ s, w p) ≤ 12*k + ∑ p ∈ triples s F, w p := by
  have each (p : Edge) (hp : p ∈ s) :
      4 * w p ≤ ((active F ∩ p).card : ℝ)*w p +
      (if (active F ∩ p).card = 3 then w p else 0) := by
    have ge := h.min_active hp
    split
    · next e => rw [e]; norm_num; linarith
    · next ne =>
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show 4 ≤ (active F ∩ p).card by omega)) (h.pos p hp)
  have low := sum_le_sum each
  rw [← mul_sum,sum_add_distrib] at low
  have up := total_cap h.cap (active F)
  rw [h.frame.2.2.2] at up
  norm_num at up
  rw [triples,sum_filter]
  linarith

/-- If p uses a dummy d, the mass of triples avoiding d costs two extra
    hits apiece on p. A single inequality handles all dummy counts. -/
theorem full {p : Edge} (hp : p ∈ fours s) : p ⊆ active F := by
  obtain ⟨ps,pc⟩ := mem_filter.mp hp
  by_contra miss
  obtain ⟨d,hd⟩ := sdiff_nonempty.mpr miss
  obtain ⟨dp,da⟩ := mem_sdiff.mp hd
  have size : (active F ∩ p).card = 3 := by
    have sub : active F ∩ p ⊆ p.erase d := fun x hx =>
      mem_erase.mpr ⟨fun eq => da (eq ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have le := card_le_card sub
    rw [card_erase_of_mem dp,pc] at le
    have := h.min_active ps
    omega
  have pt : p ∈ triples s F := mem_filter.mpr ⟨ps,size⟩
  have form := short_form (mem_filter.mpr ⟨pt,pc⟩ : p ∈ short s F) dp da
  let R := triples s F \ star s d
  have sub : R ⊆ s := fun q hq => (mem_filter.mp (mem_sdiff.mp hq).1).1
  have high (q : Edge) (hq : q ∈ R) : 2 + 1 ≤ (p ∩ q).card := by
    obtain ⟨qt,nd⟩ := mem_sdiff.mp hq
    have qs := (mem_filter.mp qt).1
    obtain ⟨x,hx⟩ := h.hi p ps q qs
    obtain ⟨xp,xq⟩ := mem_inter.mp hx
    rw [form] at xp
    have ax := (mem_insert.mp xp).resolve_left (fun eq => nd (mem_filter.mpr ⟨qs,eq ▸ xq⟩))
    have same := (h.parts pt qt).resolve_right (fun dis =>
      disjoint_left.mp dis ax (mem_inter.mpr ⟨(mem_inter.mp ax).1,xq⟩))
    have incl : active F ∩ p ⊆ p ∩ q := fun y hy =>
      mem_inter.mpr ⟨(mem_inter.mp hy).2,(mem_inter.mp (same ▸ hy : y ∈ active F ∩ q)).2⟩
    exact size.ge.trans (card_le_card incl)
  have cost := extra_cap h.hi h.pos h.cap ps sub 2 high
  rw [pc] at cost
  norm_num at cost
  have cut : (∑ q ∈ triples s F, w q) ≤ (∑ q ∈ R, w q) + load s w d := by
    have le : (∑ q ∈ triples s F ∩ star s d, w q) ≤ load s w d :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun q hq _ =>
        (h.pos q (mem_filter.mp hq).1))
    have split : (∑ q ∈ R, w q) + (∑ q ∈ triples s F ∩ star s d, w q) =
        ∑ q ∈ triples s F, w q := by
      have eq : R = triples s F \ (triples s F ∩ star s d) := by ext; simp only [R,mem_sdiff,mem_inter]; tauto
      rw [eq, sum_sdiff inter_subset_left]
    linarith
  linarith [h.cap d,h.many,h.dense]

/-- A physical triple through x gives three capacity constraints to add
    to the fifteen global ones. Every type costs at least five in this
    combined count, and each triple through x costs at least eight. -/
theorem light {x : Site} (xa : x ∈ active F) :
    3 * load (triples s F) w x < ∑ p ∈ triples s F, w p := by
  have big : 10*k < 3 * ∑ p ∈ s, w p := h.dense
  have many := h.many
  by_cases empty : star (triples s F) x = ∅
  · rw [load,empty,sum_empty]
    have nonneg : 0 ≤ k := by
      apply le_trans _ (h.cap x)
      exact sum_nonneg (fun p hp => (h.pos p (mem_filter.mp hp).1))
    linarith
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨pt,xp⟩ := mem_filter.mp hp
  obtain ⟨ps,pc⟩ := mem_filter.mp pt
  let B := active F ∩ p
  have b : B.card = 3 := pc
  have each (q : Edge) (hq : q ∈ s) :
      5*w q + 3*(if (active F ∩ q).card = 3 ∧ x ∈ q then w q else 0) ≤
      (q.card : ℝ)*w q + ((B ∩ q).card : ℝ)*w q := by
    have low : 4 ≤ q.card := by
      by_contra! small
      have bound := extra_cap h.hi h.pos h.cap hq (empty_subset s) 0
        (fun u hu => False.elim (notMem_empty u hu))
      have kn : 0 ≤ k :=
        le_trans (sum_nonneg (fun p hp => (h.pos p (mem_filter.mp hp).1))) (h.cap x)
      have up : (q.card : ℝ)*k ≤ 3*k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show q.card ≤ 3 by omega)) kn
      simp only [sum_empty,mul_zero,add_zero] at bound
      linarith
    have num : 5 + 3*(if (active F ∩ q).card = 3 ∧ x ∈ q then 1 else 0) ≤
        q.card + (B ∩ q).card := by
      rcases low.eq_or_lt with eq|gt
      · have full := h.full (mem_filter.mpr ⟨hq,eq.symm⟩ : q ∈ fours s)
        obtain ⟨y,hy⟩ := h.hi p ps q hq
        obtain ⟨yp,yq⟩ := mem_inter.mp hy
        have hit : 0 < (B ∩ q).card :=
          card_pos.mpr ⟨y,mem_inter.mpr ⟨mem_inter.mpr ⟨full yq,yp⟩,yq⟩⟩
        rw [inter_eq_right.mpr full]
        split <;> omega
      · split
        · next flag =>
            have qt : q ∈ triples s F := mem_filter.mpr ⟨hq,flag.1⟩
            have same := (h.parts pt qt).resolve_right (fun dis => disjoint_left.mp dis
              (mem_inter.mpr ⟨xa,xp⟩) (mem_inter.mpr ⟨xa,flag.2⟩))
            have incl : B ⊆ q := fun y hy =>
              (mem_inter.mp (same ▸ hy : y ∈ active F ∩ q)).2
            rw [inter_eq_left.mpr incl,b]
            omega
        · omega
    split <;> rename_i flag
    · rw [ite_eq_left flag] at num
      have v : (8:ℝ) ≤ q.card + ((B ∩ q).card : ℝ) := by
        exact_mod_cast (show 8 ≤ q.card + (B ∩ q).card by omega)
      linarith [mul_le_mul_of_nonneg_right v (h.pos q hq)]
    · rw [ite_eq_right flag] at num
      have v : (5:ℝ) ≤ q.card + ((B ∩ q).card : ℝ) := by
        exact_mod_cast (show 5 ≤ q.card + (B ∩ q).card by omega)
      linarith [mul_le_mul_of_nonneg_right v (h.pos q hq)]
  have low := sum_le_sum each
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib] at low
  have full := total_cap h.cap univ
  simp only [univ_inter,card_univ,Fintype.card_fin] at full
  have top := total_cap h.cap B
  rw [b] at top
  norm_num at full top
  unfold triples at many
  rw [load,star,triples,filter_filter,sum_filter]
  linarith

end Selection
end Stars15.Envelope
