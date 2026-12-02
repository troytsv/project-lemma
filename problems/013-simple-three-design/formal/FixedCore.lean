import Coverage
import CycleBridge

namespace Design16.LeePrefix
open Finset

set_option maxRecDepth 8000

def seven : Finset Block := {A,B,C,D,E,F,G}
def interior : Finset Block := {B,C,D,E,F}

def legalColumn (b : Block) : Prop :=
  (∀ x ∈ seven, (x ∩ b).card = 0 ∨ (x ∩ b).card = 2 ∨ (x ∩ b).card = 3) ∧
  (∀ x ∈ interior, ¬ Disjoint x b) ∧
  (∀ x ∈ seven, ∀ y ∈ seven, x ≠ y → (b ∩ x ∩ y).card ≤ 2)

theorem physical_columns (family : Finset Block) (hk : ∀ b ∈ family, b.card = 6)
    (hp : ∀ q : Block, q.card = 2 → incidence family q = 5)
    (ht : ∀ q : Block, q.card = 3 → incidence family q = 1 ∨ incidence family q = 2)
    (sub : seven ⊆ family) {b : Block} (hb : b ∈ family \ seven) : legalColumn b := by
  obtain ⟨hbf, hb7⟩ := mem_sdiff.mp hb
  have hh := IdealDerived.physical_ideal_intersections family hk hp ht
  have bridges := CycleBridge.physical_cycle_bridge family hk hp ht
  have belongs : interior ⊆ seven := by decide
  have twoOutside : ∀ x ∈ interior, ∃ u ∈ seven, ∃ v ∈ seven,
      u ≠ v ∧ Disjoint x u ∧ Disjoint x v := by
    intro x hx
    simp only [interior, mem_insert, mem_singleton] at hx
    rcases hx with h | h | h | h | h <;> subst x
    · exact ⟨A, by decide, C, by decide, by decide⟩
    · exact ⟨B, by decide, D, by decide, by decide⟩
    · exact ⟨C, by decide, E, by decide, by decide⟩
    · exact ⟨D, by decide, F, by decide, by decide⟩
    · exact ⟨E, by decide, G, by decide, by decide⟩
  refine ⟨fun x hx => (hh x (sub hx)).1 b hbf (fun h => hb7 (h ▸ hx)), ?_, ?_⟩
  · intro x hx hxb
    obtain ⟨u, hu, v, hv, huv, hxu, hxv⟩ := twoOutside x hx
    have ins : ({u,v} : Finset Block) ⊆ family.filter (Disjoint x) := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_filter.mpr ⟨sub hu,hxu⟩
      · exact mem_filter.mpr ⟨sub hv,hxv⟩
    have eq : ({u,v} : Finset Block) = family.filter (Disjoint x) :=
      eq_of_subset_of_card_le ins (by rw [(hh x (sub (belongs hx))).2]; simp [huv])
    have mem : b ∈ ({u,v} : Finset Block) := eq ▸ mem_filter.mpr ⟨hbf,hxb⟩
    simp only [mem_insert, mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact hb7 hu
    · exact hb7 hv
  · intro x hx y hy hxy
    exact bridges.2.2 b hbf x (sub hx) y (sub hy) (fun h => hb7 (h ▸ hx))
      (fun h => hb7 (h ▸ hy)) hxy

theorem legal_numeric {b : Block} (h : legalColumn b) :
    (∀ a ∈ [B,C,D,E,F], (a ∩ b).card = 2 ∨ (a ∩ b).card = 3) ∧
    (∀ a ∈ [A,G], (a ∩ b).card = 0 ∨ (a ∩ b).card = 2 ∨ (a ∩ b).card = 3) ∧
    (∀ a ∈ [A,B,C,D,E,F,G], ∀ d ∈ [A,B,C,D,E,F,G], a = d ∨ (a ∩ d ∩ b).card ≤ 2) := by
  have middle : ∀ x ∈ [B,C,D,E,F], x ∈ interior := by intro x hx; simpa [interior] using hx
  have all7 : ∀ x ∈ [A,B,C,D,E,F,G], x ∈ seven := by intro x hx; simpa [seven] using hx
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hxI := middle x hx
    have incl : interior ⊆ seven := by decide
    rcases h.1 x (incl hxI) with hz | good
    · exact False.elim (h.2.1 x hxI (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz)))
    · exact good
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact h.1 _ (by decide)
  · intro x hx y hy
    by_cases he : x = y
    · exact Or.inl he
    · exact Or.inr (by simpa only [inter_assoc, inter_comm, inter_left_comm] using
                         h.2.2 x (all7 x hx) y (all7 y hy) he)

theorem impossible_price (family : Finset Block) (hk : ∀ b ∈ family, b.card = 6)
    (hp : ∀ q : Block, q.card = 2 → incidence family q = 5)
    (ht : ∀ q : Block, q.card = 3 → incidence family q = 1 ∨ incidence family q = 2)
    (sub : seven ⊆ family) (ts : List (Block × ℤ))
    (sizes : ∀ t ∈ ts, t.1.card = 1 ∨ t.1.card = 2 ∨ t.1.card = 3)
    (price : lowerPrice seven ts = -361)
    (upper : ∀ b : Block, b.card = 6 → legalColumn b → blockPrice ts b ≤ -13) : False := by
  obtain ⟨total, single⟩ := OddDerived.two_parameters (U := (univ : Block))
    (by decide) (fun b hb => ⟨subset_univ _, hk b hb⟩) (fun q _ => hp q)
  have one : ∀ q : Block, q.card = 1 → incidence family q = 14 := by
    intro q hq
    obtain ⟨x,rfl⟩ := card_eq_one.mp hq
    exact single x (mem_univ _)
  have low := bounded_family sub one hp ht ts sizes
  have amt : (family \ seven).card = 28 := by
    rw [card_sdiff_of_subset sub,total]
    decide
  have hi : ∑ b ∈ family \ seven, blockPrice ts b ≤
      ∑ _b ∈ family \ seven, (-13 : ℤ) := by
    apply sum_le_sum
    exact fun b hb => upper b (hk b (mem_sdiff.mp hb).1) (physical_columns family hk hp ht sub hb)
  rw [price] at low
  simp [amt] at hi
  omega

end Design16.LeePrefix
