module

public import Lemma030.Examples

@[expose] public section

/-! Joint statements for the two reductions, the correlation estimate and
the sharp inequalities. Counts refer to the actual finite sets. -/
namespace Reflection
open Finset

section Group
variable {G : Type} [AddCommGroup G] [DecidableEq G] {B : Finset G}

theorem group_moments (h : Free B) :
    (∑ t ∈ off B, f B t) = mass B ∧ (∑ t ∈ off B, f B t ^ 2) = mass B + E B ∧
      ∀ k : ℕ, (2*k+1)*mass B ≤ mass B + E B + (off B).card*(k*(k+1)) :=
  ⟨first h,second h,discrete h⟩

theorem group_packing (h : Free B) :
    (∀ b ∈ B, ∀ v ∈ B, v ≠ b → 2*r B (v-b) + c B (b+v) ≤ B.card + 2) ∧
    (∀ b ∈ B, ∑ v ∈ B.erase b, c B (b+v) + 1 =
      ∑ v ∈ B.erase b, r B (v-b) + B.card) ∧
    (∃ q : ℕ, X B = mass B + 8*q) :=
  ⟨fun _ hb _ hv hn => packing h hb hv hn,fun _ hb => row h hb,mod_eight h⟩

theorem group_bound (h : Free B) (h2 : Double G) (h3 : Triple G) :
    (∀ d : G, d ≠ 0 → 2*(r B d + r B (d+d)) ≤ B.card + r B (d+d+d)) ∧
    3*E B ≤ B.card * mass B ∧ 3*mass B ≤ (B.card+3)*(off B).card ∧
    (3*E B = B.card * mass B → ∀ d ∈ D B, 3*r B d = B.card ∧
      r B (d+d) = r B d ∧ r B (d+d+d) = r B d) :=
  ⟨fun _ hd => chain h hd (h2.nonzero hd),correlation h h2 h3,quantitative h h2 h3,
   (rigid h h2 h3).2⟩

end Group

variable {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}

theorem transfer (A B : Finset (ZMod p)) (hp : 2 < p) :
    loss A B = (centres A B).card ∧ Free (centres A B) ∧
    Disjoint (off (centres A B)) (A ∪ B) ∧
    sums A B \ restricted A B = (centres A B).image (fun x => x+x) :=
  ⟨loss_eq A B (double_prime hp),centres_free A B (double_prime hp),avoids_union A B,
   lost_image A B⟩

theorem sharp_reflections (hf : Free B) (hn : 5 ≤ B.card) :
    3*B.card ≤ (values B).card ∧
    ((values B).card = 3*B.card ↔ p = 19 ∧ Similar B (seed p)) :=
  ⟨all_primes hf hn,reflection_equality hn hf⟩

theorem sharp_loss (he : 5 ≤ loss A B) :
    (A ∪ B).card + 2*loss A B ≤ p ∧
    ((A ∪ B).card + 2*loss A B = p ↔ p = 19 ∧ Fits A B) :=
  ⟨arbitrary_pair he,pair_equality he⟩

theorem strict_bounds (hf : Free B) (hn : 4 ≤ B.card) :
    3*E B < B.card*mass B ∧ 3*mass B < (B.card+3)*(off B).card :=
  ⟨strict_energy hf hn,strict_quantitative hf hn⟩

theorem five_minimum (hf : Free B) (hn : B.card = 5) : 16 ≤ (values B).card :=
  strict_five hf hn

theorem four_classification (hf : Free B) (hn : B.card = 4) :
    (values B).card < 12 ↔
    (p = 11 ∧ Similar B (quad p 4)) ∨ (p = 13 ∧ Similar B (quad p 9)) := by
  have := split_card B
  constructor
  · exact fun _ => low_four hf hn (by omega)
  · obtain ⟨_,_,_,_,h7,h6,_⟩ := small_facts
    rintro (⟨rfl,hs⟩|⟨rfl,hs⟩) <;> have := hs.off_card <;> omega

end Reflection
