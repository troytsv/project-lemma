module

public import Lemma031.Equal

@[expose] public section

open Finset
namespace Stars15.Envelope

structure Aff (F Q : Family) (w : Edge → ℕ) : Prop where
  rows : Rows F
  cap : ∀ x, deg F x ≤ 3
  pos : ∀ p ∈ Q, 0 < w p
  five : ∀ p ∈ Q, p.card = 5
  hit : ∀ p ∈ Q, ∀ q ∈ Q, (p ∩ q).Nonempty
  low : ∀ p ∈ Q, ∀ r ∈ F, (p ∩ r).Nonempty
  high : ∀ p ∈ Q, ∀ r ∈ F, (p ∩ r).card ≤ 3
  loads : ∀ x, (∑ p ∈ star Q x, w p) = if x ∈ active F then 11 else 26
  mass : ∑ p ∈ Q, w p = 42

theorem Rare.frame {s : Family} {w : Edge → ℕ} (h : Rare s w) :
    Aff (Original.fours s) (rest s) w := by
  refine ⟨h.rows,h.deg3,fun p hp => h.pos p (mem_sdiff.mp hp).1,h.tight.1,
    fun p hp q hq => h.hit p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1,
    fun p hp r hr => h.hit p (mem_sdiff.mp hp).1 r (mem_filter.mp hr).1,?_,h.loads,?_⟩
  · intro p hp r hr
    obtain ⟨ps,nf⟩ := mem_sdiff.mp hp
    have a := h.lim hr ps (fun eq => nf (eq.symm ▸ hr))
    rw [inter_comm]
    have := Nat.le_mul_of_pos_right ((r ∩ p).card-1) (h.pos p ps)
    omega
  · have inc : Original.fours s ⊆ s := filter_subset _ _
    have a : (∑ p ∈ rest s, w p) + (∑ p ∈ Original.fours s, w p) = 87 :=
      (sum_sdiff inc).trans h.mass
    rw [(forced87 h.toPhysical h.few).2.1] at a
    omega

def LineClass (F : Family) (D : Edge) : Prop :=
  D.card = 3 ∧ ∀ r ∈ F, (D ∩ r).Nonempty

namespace Aff
variable {F Q : Family} {w : Edge → ℕ} (h : Aff F Q w)
include h

theorem min3 {p : Edge} (pq : p ∈ Q) : 3 ≤ (active F ∩ p).card :=
  h.rows.three_min (h.low p pq)

theorem many : 36 ≤ ∑ p ∈ triples Q F, w p := by
  have l (p : Edge) (pq : p ∈ Q) : 4*w p ≤ (active F ∩ p).card*w p +
      (if (active F ∩ p).card = 3 then w p else 0) := by
    have := h.min3 pq
    split
    · next e => rw [e]; omega
    · rw [add_zero]; exact Nat.mul_le_mul_right _ (by omega)
  have b := sum_le_sum l
  rw [←mul_sum,h.mass,sum_add_distrib,Inverse.incidences,
    sum_congr (s₁ := active F) rfl (fun x hx => (h.loads x).trans (ite_eq_left hx)),
    sum_const,smul_eq_mul,h.rows.twelve h.cap,←sum_filter] at b
  unfold triples
  omega

theorem classOf {p : Edge} (pt : p ∈ triples Q F) : LineClass F (active F ∩ p) :=
  ⟨(mem_filter.mp pt).2,trim_hits (h.low p (mem_filter.mp pt).1)⟩

theorem old {D : Edge} (d : LineClass F D) : D ⊆ active F := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, by rw [(h.rows.triple_exact h.cap d.1 d.2).1 x hx]; decide⟩

theorem eqClass {D E : Edge} (d : LineClass F D) (e : LineClass F E) {x : Site}
    (xd : x ∈ D) (xe : x ∈ E) : D = E :=
  (h.rows.parallel h.cap d.1 d.2 e.1 e.2).resolve_right (fun a => disjoint_left.mp a xd xe)

theorem cover {D : Edge} (old : D ⊆ active F) (n : D.card ≤ 3)
    (all : ∀ p ∈ triples Q F, (D ∩ p).Nonempty) : False := by
  have cost := sum_le_sum (s := triples Q F) (fun p hp =>
    Nat.le_mul_of_pos_left (w p) (card_pos.mpr (all p hp)))
  have sub : triples Q F ⊆ Q := filter_subset _ _
  have total : ∑ p ∈ Q, (D ∩ p).card*w p ≤ 33 := by
    rw [Inverse.incidences,sum_congr rfl (fun x hx => (h.loads x).trans (ite_eq_left (old hx))),
        sum_const,smul_eq_mul]
    omega
  have := cost.trans ((sum_le_sum_of_subset sub).trans total)
  have := h.many
  omega

theorem through {x : Site} (xa : x ∈ active F) :
    ∃ p ∈ triples Q F, x ∈ p := by
  obtain ⟨r,hr⟩ := card_pos.mp (mem_filter.mp xa).2
  obtain ⟨rf,xr⟩ := mem_filter.mp hr
  by_contra! bad
  refine h.cover (D := r.erase x) (fun y hy =>
    mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨r,mem_filter.mpr ⟨rf,(mem_erase.mp hy).2⟩⟩⟩)
    (by rw [card_erase_of_mem xr,h.rows.four r rf]) ?_
  intro p pt
  obtain ⟨z,hz⟩ := h.low p (mem_filter.mp pt).1 r rf
  obtain ⟨zp,zr⟩ := mem_inter.mp hz
  exact ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨fun e => bad p pt (e ▸ zp),zr⟩,zp⟩⟩

end Aff
end Stars15.Envelope
