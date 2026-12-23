module

public import Lemma031.Cover

@[expose] public section

open Finset
namespace Stars15.Envelope

def extra (Q F : Family) := Q \ triples Q F

structure Tip (F : Family) (p A B : Edge) (x d : Site) : Prop where
  a : LineClass F A
  b : LineClass F B
  xb : x ∈ B
  xa : x ∉ A
  da : d ∉ active F
  eq : p = insert d (insert x A)

namespace Aff
variable {F Q : Family} {w : Edge → ℕ} (h : Aff F Q w)
include h

theorem trim {p D : Edge} (pq : p ∈ Q) (d : LineClass F D) (sub : D ⊆ p) :
    ¬ p ⊆ active F := by
  intro old
  obtain ⟨x,xd⟩ := card_pos.mp (show 0 < D.card by rw [d.1]; decide)
  refine h.cover (D := insert x (p \ D)) (insert_subset (h.old d xd) (sdiff_subset.trans old))
    ((card_insert_le _ _).trans (by rw [card_sdiff_of_subset sub,h.five p pq,d.1])) ?_
  intro t tt
  obtain ⟨y,hy⟩ := h.hit p pq t (mem_filter.mp tt).1
  obtain ⟨yp,yt⟩ := mem_inter.mp hy
  by_cases yd : y ∈ D
  · have e := h.eqClass d (h.classOf tt) yd (mem_inter.mpr ⟨old yp,yt⟩)
    exact ⟨x,mem_inter.mpr ⟨mem_insert_self _ _,(mem_inter.mp (e ▸ xd : x ∈ active F ∩ t)).2⟩⟩
  · exact ⟨y,mem_inter.mpr ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨yp,yd⟩),yt⟩⟩

theorem shape {p : Edge} (pe : p ∈ extra Q F) :
    ∃ A B x d, Tip F p A B x d := by
  obtain ⟨pq,nt⟩ := mem_sdiff.mp pe
  obtain ⟨A,a,sub⟩ := h.full pq
  obtain ⟨d,hd⟩ := sdiff_nonempty.mpr (h.trim pq a sub)
  obtain ⟨dp,da⟩ := mem_sdiff.mp hd
  have ne : ¬ active F ∩ p ⊆ A := by
    intro ss
    exact nt (mem_filter.mpr ⟨pq,le_antisymm ((card_le_card ss).trans a.1.le) (h.min3 pq)⟩)
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr ne
  obtain ⟨xa,xp⟩ := mem_inter.mp (mem_sdiff.mp hx).1
  have nx := (mem_sdiff.mp hx).2
  obtain ⟨t,tt,xt⟩ := h.through xa
  have inside := insert_subset dp (insert_subset xp sub)
  have out : d ∉ insert x A := fun hd => da (insert_subset xa (h.old a) hd)
  exact ⟨A,active F ∩ t,x,d,a,h.classOf tt,mem_inter.mpr ⟨xa,xt⟩,nx,da,
    (eq_of_subset_of_card_le inside (by
      rw [card_insert_of_notMem out,card_insert_of_notMem nx,a.1,h.five p pq])).symm⟩

theorem cut {p A B : Edge} {x d : Site} (e : Tip F p A B x d) :
    active F ∩ p = insert x A := by
  have sub := insert_subset (h.old e.b e.xb) (h.old e.a)
  rw [e.eq]
  ext i
  simp only [mem_inter,mem_insert]
  exact ⟨fun h' => h'.2.resolve_left (fun eq => e.da (eq ▸ h'.1)),
    fun hi => ⟨sub (mem_insert.mpr hi),Or.inr hi⟩⟩

theorem width {p : Edge} (pe : p ∈ extra Q F) : (active F ∩ p).card = 4 := by
  obtain ⟨_,_,_,_,e⟩ := h.shape pe
  rw [h.cut e,card_insert_of_notMem e.xa,e.a.1]

theorem totals : (∑ p ∈ triples Q F, w p) = 36 ∧ (∑ p ∈ extra Q F, w p) = 6 := by
  have a : (∑ p ∈ extra Q F, w p) + (∑ p ∈ triples Q F, w p) = 42 :=
    (sum_sdiff (show triples Q F ⊆ Q from filter_subset _ _)).trans h.mass
  have b : (∑ p ∈ extra Q F, (active F ∩ p).card*w p) +
      (∑ p ∈ triples Q F, (active F ∩ p).card*w p) =
      ∑ p ∈ Q, (active F ∩ p).card*w p :=
    sum_sdiff (show triples Q F ⊆ Q from filter_subset _ _)
  rw [Inverse.incidences Q, sum_congr (s₁ := active F) rfl (fun x hx =>
    (h.loads x).trans (ite_eq_left hx)),sum_const,smul_eq_mul,h.rows.twelve h.cap,
    sum_congr (s₁ := extra Q F) rfl (fun p hp => congrArg (· * w p) (h.width hp)),
    sum_congr (s₁ := triples Q F) rfl (fun p hp =>
      congrArg (· * w p) (show (active F ∩ p).card = 3 from (mem_filter.mp hp).2)),
    ← mul_sum,← mul_sum] at b
  omega

end Aff
end Stars15.Envelope
