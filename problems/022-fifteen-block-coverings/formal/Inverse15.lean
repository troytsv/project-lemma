import Grid15
import Nine15
import Reduce15
import Integer15
import Construct15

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

#print axioms restore
#print axioms ceiling
#print axioms exact_ratio
end Stars15.Inverse
